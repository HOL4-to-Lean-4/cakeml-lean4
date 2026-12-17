(* Typed kernel export of every stored theorem, definition and axiom of the milestone-1 theories,
   plus the constants and type operators each theory declares.
   Adapted from candle-hol4-lean4-study/tools/hol4_query/export_statements.sml.
   Run with `hol run` from run_export.sh. Environment: EXPORT_THYS (file with one theory per
   line: absolute path without Theory), EXPORT_OUT (output file). No proofs are read: the exporter only looks at the stored
   statement of each theory object.
   Terms are raw kernel terms with every type explicit, so no parser, overload or pretty-printer
   setting affects them. Encoding, per record:
     "tys": interned types; a type is "'a" (type variable) or ["thy$tyop", i1, .., in] (indices into tys)
     terms: ["v",name,ty] ["c","thy$name",ty] ["a",f,x] ["l",name,ty,body]   (ty = index into tys) *)
open HolKernel boolLib;

val thys =
  let val f = TextIO.openIn (valOf (OS.Process.getEnv "EXPORT_THYS"))
      fun go acc = case TextIO.inputLine f of
          NONE => rev acc
        | SOME l => let val s = String.implode (List.filter (fn c => not (Char.isSpace c)) (String.explode l))
                    in go (if s = "" then acc else s :: acc) end
      val r = go [] in TextIO.closeIn f; r end;
val _ = List.app (fn t => load (t ^ "Theory")) thys;
val thys = map OS.Path.file thys;
val _ = Globals.linewidth := 120;

val outf = TextIO.openOut (valOf (OS.Process.getEnv "EXPORT_OUT"));
fun out s = TextIO.output (outf, s);
fun q s =
  let fun c #"\"" = "\\\"" | c #"\\" = "\\\\" | c #"\n" = "\\n"
        | c x = if Char.ord x < 32 then "\\u" ^ StringCvt.padLeft #"0" 4 (Int.fmt StringCvt.HEX (Char.ord x)) else str x
  in "\"" ^ String.translate c s ^ "\"" end;

(* per-record interning of types *)
val tab : (string, int) Binarymap.dict ref = ref (Binarymap.mkDict String.compare);
val tys : string list ref = ref [];
val cnt = ref 0;
fun reset () = (tab := Binarymap.mkDict String.compare; tys := []; cnt := 0);
fun intern (s : string) =
  case Binarymap.peek (!tab, s) of
    SOME i => i
  | NONE => let val i = !cnt in tab := Binarymap.insert (!tab, s, i); tys := s :: !tys; cnt := i + 1; i end;
fun ty t =
  if is_vartype t then intern (q (dest_vartype t))
  else let val {Thy, Tyop, Args} = dest_thy_type t
           val is = map ty Args
       in intern ("[" ^ String.concatWith "," (q (Thy ^ "$" ^ Tyop) :: map Int.toString is) ^ "]") end;
(* The text is collected as a list of pieces: joining strings at every level would copy the rest of the term each time,
   which takes hours on the long nested code tables of the compiler bootstrap. *)
val buf : string list ref = ref [];
fun put s = buf := s :: !buf;
fun emit t =
  if is_var t then let val (n, y) = dest_var t in put ("[\"v\"," ^ q n ^ "," ^ Int.toString (ty y) ^ "]") end
  else if is_const t then let val {Thy, Name, Ty} = dest_thy_const t
       in put ("[\"c\"," ^ q (Thy ^ "$" ^ Name) ^ "," ^ Int.toString (ty Ty) ^ "]") end
  else if is_comb t then let val (f, x) = dest_comb t in put "[\"a\","; emit f; put ","; emit x; put "]" end
  else let val (b, body) = dest_abs t
           val (n, y) = dest_var b
       in put ("[\"l\"," ^ q n ^ "," ^ Int.toString (ty y) ^ ","); emit body; put "]" end;
fun tm t = (buf := []; emit t; let val r = String.concat (rev (!buf)) in buf := []; r end);
(* Size and depth of a term. Two limits: above PP_MAX nodes HOL's pretty printer can run out of memory (over 38 GB on the
   compiled code of backend_x64_eval), so "pretty" is only a note; above PP_MAX nodes or DEPTH_MAX levels the term is written
   as a flat shared node list instead of nested JSON, because JSON readers refuse deep nesting (Python: about 1000 levels). *)
val PP_MAX = 100000;
val DEPTH_MAX = 900;
fun measure t =
  let val n = ref 0
      fun go t = (n := !n + 1;
                  if is_comb t then let val (f, x) = dest_comb t val a = go f val b = go x in 1 + Int.max (a, b) end
                  else if is_abs t then 1 + go (#2 (dest_abs t)) else 1)
      val d = go t in (!n, d) end;

(* Flat form: "nodes" lists every distinct subterm once, children before parents:
     ["v",name,ty] ["c","thy$name",ty] ["a",f,x] ["l",name,ty,body]   (f, x, body = indices into "nodes"; ty into "tys")
   and "hyps"/"concl" are indices into "nodes". Applications are found again through a hash table on (f, x). *)
val nodes : string list ref = ref [];
val nn = ref 0;
fun add s = (nodes := s :: !nodes; nn := !nn + 1; !nn - 1);
val atoms : (term, int) Redblackmap.dict ref = ref (Redblackmap.mkDict Term.compare);
val absd : ((string * int * int), int) Redblackmap.dict ref =
  ref (Redblackmap.mkDict (fn ((a, b, c), (x, y, z)) => case String.compare (a, x) of
         EQUAL => (case Int.compare (b, y) of EQUAL => Int.compare (c, z) | r => r) | r => r));
val hsize = ref 65536;
val hf = ref (Array.array (65536, ~1)); val hx = ref (Array.array (65536, 0)); val hv = ref (Array.array (65536, 0));
val hn = ref 0;
fun slot (f, x) =
  let val m = !hsize
      fun go i = let val g = Array.sub (!hf, i)
                 in if g = ~1 orelse (g = f andalso Array.sub (!hx, i) = x) then i else go (if i + 1 = m then 0 else i + 1) end
  in go ((f * 1000003 + x * 7919) mod m) end;
fun hput (f, x, v) = let val i = slot (f, x) in Array.update (!hf, i, f); Array.update (!hx, i, x); Array.update (!hv, i, v); hn := !hn + 1 end;
fun grow () =
  let val (a, b, c) = (!hf, !hx, !hv) val m = 2 * !hsize
  in hsize := m; hf := Array.array (m, ~1); hx := Array.array (m, 0); hv := Array.array (m, 0); hn := 0;
     Array.appi (fn (i, f) => if f = ~1 then () else hput (f, Array.sub (b, i), Array.sub (c, i))) a end;
fun resetdag () =
  (nodes := []; nn := 0; atoms := Redblackmap.mkDict Term.compare; hn := 0; hsize := 65536;
   absd := Redblackmap.mkDict (fn ((a, b, c), (x, y, z)) => case String.compare (a, x) of
         EQUAL => (case Int.compare (b, y) of EQUAL => Int.compare (c, z) | r => r) | r => r);
   hf := Array.array (65536, ~1); hx := Array.array (65536, 0); hv := Array.array (65536, 0));
fun dag t =
  if is_comb t then
    let val (g, y) = dest_comb t
        val f = dag g val x = dag y
        val i = slot (f, x)
    in if Array.sub (!hf, i) <> ~1 then Array.sub (!hv, i)
       else let val v = add ("[\"a\"," ^ Int.toString f ^ "," ^ Int.toString x ^ "]")
            in hput (f, x, v); if 2 * !hn > !hsize then grow () else (); v end
    end
  else if is_abs t then
    let val (b, body) = dest_abs t
        val (n, y) = dest_var b
        val yi = ty y val bi = dag body
    in case Redblackmap.peek (!absd, (n, yi, bi)) of SOME i => i
       | NONE => let val v = add ("[\"l\"," ^ q n ^ "," ^ Int.toString yi ^ "," ^ Int.toString bi ^ "]")
                 in absd := Redblackmap.insert (!absd, (n, yi, bi), v); v end end
  else case Redblackmap.peek (!atoms, t) of SOME i => i
       | NONE => let val v = add (if is_var t then let val (n, y) = dest_var t in "[\"v\"," ^ q n ^ "," ^ Int.toString (ty y) ^ "]" end
                                  else let val {Thy, Name, Ty} = dest_thy_const t in "[\"c\"," ^ q (Thy ^ "$" ^ Name) ^ "," ^ Int.toString (ty Ty) ^ "]" end)
                 in atoms := Redblackmap.insert (!atoms, t, v); v end;
val DAG_ALL = isSome (OS.Process.getEnv "EXPORT_DAG_ALL");   (* for the round-trip test in workflow/export/check_dag.py *)
(* the JSON fields "hyps", "concl" (and "nodes"), and the node count of the conclusion *)
fun terms_json th =
  let val ts = hyp th @ [concl th]
      val ms = map measure ts
      val big = DAG_ALL orelse List.exists (fn (n, d) => n > PP_MAX orelse d > DEPTH_MAX) ms
      val js = if big then (resetdag (); map (Int.toString o dag) ts) else map tm ts
      val r = "\"hyps\":[" ^ String.concatWith "," (List.take (js, length js - 1)) ^ "],\"concl\":" ^ List.last js
              ^ (if big then ",\"nodes\":[" ^ String.concatWith "," (rev (!nodes)) ^ "]" else "")
  in if big then resetdag () else (); (r, #1 (List.last ms)) end;
fun pretty n th = if n > PP_MAX then "<pretty text omitted: " ^ Int.toString n ^ " term nodes>" else thm_to_string th;
fun tysjson () = "[" ^ String.concatWith "," (rev (!tys)) ^ "]";

fun kind_of DB.Thm = "theorem" | kind_of DB.Def = "definition" | kind_of DB.Axm = "axiom";
fun line_of (DB.Located {linenum, ...}) = Int.toString linenum | line_of _ = "0";
fun thm_rec thy (((_, name), (th, {private, loc, class})) : DB.data) =
  (reset ();
   let val (ts, n) = terms_json th
       val pp = pretty n th
   in out ("{\"thy\":" ^ q thy ^ ",\"name\":" ^ q name ^ ",\"kind\":" ^ q (kind_of class)
           ^ ",\"private\":" ^ Bool.toString private ^ ",\"line\":" ^ line_of loc
           ^ "," ^ ts
           ^ ",\"tys\":" ^ tysjson () ^ ",\"pretty\":" ^ q pp ^ "}\n") end)
  handle e => out ("{\"thy\":" ^ q thy ^ ",\"name\":" ^ q name ^ ",\"kind\":\"error\",\"err\":" ^ q (exnMessage e) ^ "}\n");
fun const_rec thy c =
  (reset ();
   let val {Name, Ty, ...} = dest_thy_const c
       val i = ty Ty
   in out ("{\"thy\":" ^ q thy ^ ",\"name\":" ^ q Name ^ ",\"kind\":\"constant\",\"ty\":" ^ Int.toString i
           ^ ",\"tys\":" ^ tysjson () ^ "}\n") end)
  handle e => out ("{\"thy\":" ^ q thy ^ ",\"kind\":\"error\",\"err\":" ^ q (exnMessage e) ^ "}\n");
fun tyop_rec thy (name, arity) =
  out ("{\"thy\":" ^ q thy ^ ",\"name\":" ^ q name ^ ",\"kind\":\"type\",\"arity\":" ^ Int.toString arity ^ "}\n");
fun one thy =
  (List.app (thm_rec thy) (DB.thy thy);
   List.app (const_rec thy) (Theory.constants thy);
   List.app (tyop_rec thy) (Theory.types thy));
val _ = List.app one thys;
val _ = TextIO.closeOut outf;
