import CakeML.Semantics.Tokens
import CakeML.Prelude.Location
import CakeML.Prelude.AsciiNumbers

namespace lexer_fun

open location (locn locs)
open string ASCIInumbers
open tokens (token path)

/- HOL4: Datatype:
  symbol = StringS string
         | CharS char
         | NumberS int
         | WordS num
         | LongS (string list) string (* ["Foo";"Bar"] "<" is Foo.Bar.< *)
         | FFIS string
         | OtherS string
         | ErrorS -/
inductive symbol where
  | StringS : string → symbol
  | CharS : char → symbol
  | NumberS : Int → symbol
  | WordS : Nat → symbol
  | LongS : List string → string → symbol
  | FFIS : string → symbol
  | OtherS : string → symbol
  | ErrorS
  deriving DecidableEq, Inhabited

/- HOL4: Definition mkCharS_def:
  (mkCharS (StringS s) = if LENGTH s = 1 then CharS (HD s)
                         else ErrorS) /\
  (mkCharS _ = ErrorS) -/
def mkCharS : symbol → symbol
  | .StringS [c] => .CharS c
  | _ => .ErrorS

/- HOL4: Definition read_while_def:
  (read_while P "" s = (IMPLODE (REVERSE s),"")) /\
  (read_while P (STRING c cs) s =
     if P c then read_while P cs (c :: s)
            else (IMPLODE (REVERSE s),STRING c cs)) -/
noncomputable def read_while (p : char → Prop) (input acc : string) : string × string := by
  classical
  exact match input with
  | [] => (acc.reverse, [])
  | c :: cs => if p c then read_while p cs (c :: acc) else (acc.reverse, c :: cs)
termination_by structural input

namespace Aux

theorem readWhile_length (p : char → Prop) (xs acc : string) :
    (read_while p xs acc).2.length ≤ xs.length := by
  induction xs generalizing acc with
  | nil => simp [read_while]
  | cons c cs ih =>
    rw [read_while]
    split
    · exact Nat.le.step (ih (c :: acc))
    · exact Nat.le_refl _

end Aux

/- HOL4: Definition is_single_char_symbol_def:
  is_single_char_symbol c = MEM c "()[]{},;" -/
def is_single_char_symbol (c : char) : Prop := c ∈ mlstring.explode (mlstring.ofString "()[]{},;")

-- HOL4: Definition isSymbol_def:
--   isSymbol c = MEM c (CHR 96 (* backquote *) :: "!%&$#+-/:<=>?@\\~^|*")
def isSymbol (c : char) : Prop := c ∈ mlstring.explode (mlstring.ofString "`!%&$#+-/:<=>?@\\~^|*")

/- HOL4: Definition next_loc_def:
  next_loc n (POSN r c) = POSN r (c+n) ∧
  next_loc n x = x -/
def next_loc (n : Nat) : locn → locn
  | .POSN r c => .POSN r (c + n)
  | l => l

/- HOL4: Definition next_line_def:
  next_line (POSN r c) = POSN (r+1) 0 ∧
  next_line x = x -/
def next_line : locn → locn
  | .POSN r _ => .POSN (r + 1) 0
  | l => l

/- HOL4: Definition read_char_as_3digits_def:
  read_char_as_3digits str =
  let ds = TAKE 3 str ;
      rest = DROP 3 str ;
  in
    if LENGTH ds < 3 then NONE
    else
      case FOLDL (λA d. case A of
                          NONE => NONE
                        | SOME A0 => if isDigit d then
                                       SOME (10 * A0 + (ORD d - 48))
                                     else NONE)
                 (SOME 0) ds of
        NONE => NONE
      | SOME ci =>
          if ci < 256 then SOME (CHR ci, rest)
          else NONE -/
def read_char_as_3digits : string → Option (char × string)
  | a :: b :: c :: rest =>
    let n := num_from_dec_string [a, b, c]
    if isDigit a ∧ isDigit b ∧ isDigit c ∧ n < 256 then some (UInt8.ofNat n, rest) else none
  | _ => none

private def charEscape (c : char) : Option char :=
  let codes : List (char × char) := [(92, 92), (34, 34), (97, 7), (98, 8),
    (116, 9), (110, 10), (118, 11), (102, 12), (114, 13)]
  (codes.find? fun p => p.1 == c).map Prod.snd

/- HOL4: Definition read_string_def:
  read_string str s (loc:locn) =
    if str = "" then (ErrorS, loc, "") else
    if HD str = #"\"" then (StringS s, loc, TL str) else
    if HD str = #"\n" then (ErrorS, next_line loc, TL str) else
    if HD str <> #"\\" then
      read_string (TL str) (s ++ [HD str]) (next_loc 1 loc)
    else
      case TL str of
      | #"\\"::cs => read_string cs (s ++ "\\") (next_loc 2 loc)
      | #"\""::cs => read_string cs (s ++ "\"") (next_loc 2 loc)
      | #"a"::cs => read_string cs (s ++ [CHR 7]) (next_loc 2 loc)
      | #"b"::cs => read_string cs (s ++ [CHR 8]) (next_loc 2 loc)
      | #"t"::cs => read_string cs (s ++ [CHR 9]) (next_loc 2 loc)
      | #"n"::cs => read_string cs (s ++ [CHR 10]) (next_loc 2 loc)
      | #"v"::cs => read_string cs (s ++ [CHR 11]) (next_loc 2 loc)
      | #"f"::cs => read_string cs (s ++ [CHR 12]) (next_loc 2 loc)
      | #"r"::cs => read_string cs (s ++ [CHR 13]) (next_loc 2 loc)
      | c::cs => if isDigit c then
                   case read_char_as_3digits (c::cs) of
                     NONE => (ErrorS, loc, c::cs)
                   | SOME (c, cs') => read_string cs' (s ++ [c])
                                                      (next_loc 4 loc)
                 else (ErrorS, loc, TL str)
      | _ => (ErrorS, loc, TL str) -/
def read_string (input acc : string) (loc : locn) : symbol × locn × string :=
  match input with
  | [] => (.ErrorS, loc, [])
  | c :: cs =>
    if c = 34 then (.StringS acc, loc, cs)
    else if c = 10 then (.ErrorS, next_line loc, cs)
    else if c ≠ 92 then read_string cs (acc ++ [c]) (next_loc 1 loc)
    else match cs with
    | [] => (.ErrorS, loc, [])
    | d :: ds =>
      match charEscape d with
      | some a => read_string ds (acc ++ [a]) (next_loc 2 loc)
      | none =>
        match ds with
        | _ :: _ :: tail =>
          match read_char_as_3digits cs with
          | none => (.ErrorS, loc, cs)
          | some (a, _) => read_string tail (acc ++ [a]) (next_loc 4 loc)
        | _ => (.ErrorS, loc, cs)
termination_by structural input

/- HOL4: Definition skip_comment_def:
  (skip_comment "" d _ = NONE) /\
  (skip_comment [x] d _ = NONE) /\
  (skip_comment (x::y::xs) d loc =
    if [x;y] = "(*" then
      skip_comment xs (d+1:num) (next_loc 2 loc)
    else if [x;y] = "*)" then
      (if d = 0 then SOME (xs, next_loc 2 loc)
       else skip_comment xs (d-1) (next_loc 2 loc))
    else if ORD x = 10 then
      skip_comment (y::xs) d (next_line loc)
    else skip_comment (y::xs) d (next_loc 1 loc)) -/
def skip_comment : string → Nat → locn → Option (string × locn)
  | x :: y :: xs, d, loc =>
    if x = 40 ∧ y = 42 then skip_comment xs (d + 1) (next_loc 2 loc)
    else if x = 42 ∧ y = 41 then
      if d = 0 then some (xs, next_loc 2 loc)
      else skip_comment xs (d - 1) (next_loc 2 loc)
    else if x = 10 then skip_comment (y :: xs) d (next_line loc)
    else skip_comment (y :: xs) d (next_loc 1 loc)
  | _, _, _ => none

/- HOL4: Definition read_FFIcall_def:
  (read_FFIcall "" acc loc = (ErrorS, loc, "")) ∧
  (read_FFIcall (c::s0) acc loc =
      if c = #")" then
        (FFIS (REVERSE acc), next_loc 2 loc, s0)
      else if c = #"\n" then (ErrorS, loc, s0)
      else if isSpace c then
        read_FFIcall s0 acc (next_loc 1 loc)
      else
        read_FFIcall s0 (c::acc) (next_loc 1 loc)) -/
def read_FFIcall : string → string → locn → symbol × locn × string
  | [], _, loc => (.ErrorS, loc, [])
  | c :: cs, acc, loc =>
    if c = 41 then (.FFIS acc.reverse, next_loc 2 loc, cs)
    else if c = 10 then (.ErrorS, loc, cs)
    else if isSpace c then read_FFIcall cs acc (next_loc 1 loc)
    else read_FFIcall cs (c :: acc) (next_loc 1 loc)

/- HOL4: Definition read_REPLcommand_def:
  (read_REPLcommand "" acc loc = (ErrorS, loc, "")) ∧
  (read_REPLcommand (c::s0) acc loc =
      if c = #"}" then
        (FFIS (REVERSE acc), loc with col updated_by (+) 2, s0)
      else if c = #"\n" then (ErrorS, loc, s0)
      else if isSpace c then
        read_REPLcommand s0 acc (loc with col updated_by (+) 1)
      else
        read_REPLcommand s0 (c::acc) (loc with col updated_by (+) 1)) -/
noncomputable def read_REPLcommand : string → string → locn → symbol × locn × string
  | [], _, loc => (.ErrorS, loc, [])
  | c :: cs, acc, loc =>
    if c = 125 then (.FFIS acc.reverse, location.locn_colupdate (· + 2) loc, cs)
    else if c = 10 then (.ErrorS, loc, cs)
    else if isSpace c then read_REPLcommand cs acc (location.locn_colupdate (· + 1) loc)
    else read_REPLcommand cs (c :: acc) (location.locn_colupdate (· + 1) loc)

/- HOL4: Definition isAlphaNumPrime_def:
  isAlphaNumPrime c <=> isAlphaNum c \/ (c = #"'") \/ (c = #"_") -/
def isAlphaNumPrime (c : char) : Prop := isAlphaNum c ∨ c = 39 ∨ c = 95

/- HOL4: Definition read_Ident_ret_def:
  read_Ident_ret acc n new_loc rest =
    if NULL acc then
      (OtherS n, new_loc, rest)
    else
      (LongS (REVERSE acc) n, new_loc, rest) -/
def read_Ident_ret (acc : List string) (n : string) (loc : locn) (rest : string) : symbol × locn × string :=
  (if acc.isEmpty then .OtherS n else .LongS acc.reverse n, loc, rest)

/- HOL4: Definition read_Ident_def:
  read_Ident [] loc acc = (ErrorS, loc, []) ∧
  read_Ident (c::str) loc acc =
    if is_single_char_symbol c then (* single character tokens, i.e. delimiters *)
      if NULL acc then
        (OtherS [c], next_loc 1 loc, str)
      else
        (ErrorS, loc, str)
    else if isSymbol c then
      let (n,rest) = read_while isSymbol str [c] in
      let new_loc = next_loc (LENGTH n) loc in
        read_Ident_ret acc n new_loc rest
    else if isAlpha c then
      let (n,rest) = read_while isAlphaNumPrime str [c] in
      let new_loc = next_loc (LENGTH n) loc in
        case rest of
        | [] => read_Ident_ret acc n new_loc rest
        | c1::rest1 =>
          if c1 = #"." then read_Ident rest1 new_loc (n::acc)
          else read_Ident_ret acc n new_loc rest
    else (* input not recognised *)
      (ErrorS, loc, str) -/
noncomputable def read_Ident (input : string) (loc : locn) (acc : List string) : symbol × locn × string := by
  classical
  exact match input with
  | [] => (.ErrorS, loc, [])
  | c :: cs =>
    if is_single_char_symbol c then
      if acc.isEmpty then (.OtherS [c], next_loc 1 loc, cs) else (.ErrorS, loc, cs)
    else if isSymbol c then
      let (n, rest) := read_while isSymbol cs [c]
      read_Ident_ret acc n (next_loc n.length loc) rest
    else if isAlpha c then
      let n := (read_while isAlphaNumPrime cs [c]).1
      let rest := (read_while isAlphaNumPrime cs [c]).2
      let l := next_loc n.length loc
      match h : rest with
      | d :: ds => if d = 46 then read_Ident ds l (n :: acc) else read_Ident_ret acc n l rest
      | [] => read_Ident_ret acc n l rest
    else (.ErrorS, loc, cs)
termination_by input.length
decreasing_by
  have hs := Aux.readWhile_length isAlphaNumPrime cs [c]
  change (read_while isAlphaNumPrime cs [c]).2 = d :: ds at h
  simp only [h, List.length_cons] at hs
  simp_wf
  omega

/- HOL4: Definition next_sym_def:
  (next_sym "" _ = NONE) /\
  (next_sym (c::str) loc =
     if c = #"\n" then (* skip new line *)
        next_sym str (next_line loc)
     else if isSpace c then (* skip blank space *)
       next_sym str (next_loc 1 loc)
     else if isDigit c then (* read number *)
       if str ≠ "" ∧ c = #"0" ∧ HD str = #"w" then
         if TL str = "" then SOME (ErrorS, Locs loc loc, "")
         else if isDigit (HD (TL str)) then
           let (n,rest) = read_while isDigit (TL str) [] in
             SOME (WordS (num_from_dec_string n),
                   Locs loc (next_loc (LENGTH n + 1) loc),
                   rest)
         else if HD(TL str) = #"x" then
           let (n,rest) = read_while isHexDigit (TL (TL str)) [] in
             SOME (WordS (num_from_hex_string n),
                   Locs loc (next_loc (LENGTH n + 2) loc),
                   rest)
         else SOME (ErrorS, Locs loc loc, TL str)
       else
         if str ≠ "" ∧ c = #"0" ∧ HD str = #"x" then
           let (n,rest) = read_while isHexDigit (TL str) [] in
             SOME (NumberS (& (num_from_hex_string n)),
                   Locs loc (next_loc (LENGTH n) loc),
                   rest)
         else
           let (n,rest) = read_while isDigit str [] in
             SOME (NumberS (&(num_from_dec_string (c::n))),
                   Locs loc (next_loc (LENGTH n) loc),
                   rest)
     else if c = #"~" /\ str <> "" /\ isDigit (HD str) then (* read negative number *)
       let (n,rest) = read_while isDigit str [] in
         SOME (NumberS (0- &(num_from_dec_string n)),
               Locs loc (next_loc (LENGTH n + 1) loc),
               rest)
     else if c = #"'" then (* read type variable *)
       let (n,rest) = read_while isAlphaNumPrime str [c] in
         SOME (OtherS n, Locs loc (next_loc (LENGTH n - 1) loc),
               rest)
     else if c = #"\"" then (* read string *)
       let (t, loc', rest) = read_string str "" (next_loc 1 loc) in
         SOME (t, Locs loc loc', rest)
     else if isPREFIX "*)" (c::str) then
       SOME (ErrorS, Locs loc (next_loc 2 loc), TL str)
     else if isPREFIX "#\"" (c::str) then
       let (t, loc', rest) = read_string (TL str) "" (next_loc 2 loc) in
         SOME (mkCharS t, Locs loc loc', rest)
     else if isPREFIX "#(" (c::str) then
       let (t, loc', rest) = read_FFIcall (TL str) "" (next_loc 2 loc) in
         SOME (t, Locs loc loc', rest)
     else if isPREFIX "(*" (c::str) then
       case skip_comment (TL str) 0 (next_loc 2 loc) of
       | NONE => SOME (ErrorS, Locs loc (next_loc 2 loc), "")
       | SOME (rest, loc') => next_sym rest loc'
     else if c = #"_" then SOME (OtherS "_", Locs loc loc, str)
     else
       let (tok,end_loc,rest) = read_Ident (c::str) loc [] in
         SOME (tok, Locs loc end_loc, rest)) -/
noncomputable def next_sym (input : string) (loc : locn) : Option (symbol × locs × string) :=
  let emit := fun s n rest => some (s, locs.Locs loc (next_loc n loc), rest)
  match input with
  | [] => none
  | c :: cs =>
    if c = 10 then next_sym cs (next_line loc)
    else if isSpace c then next_sym cs (next_loc 1 loc)
    else if isDigit c then
      if c = 48 ∧ cs.head? = some 119 then
        match cs.tail with
        | [] => emit .ErrorS 0 []
        | d :: ds =>
          if isDigit d then
            let (n, rest) := read_while isDigit (d :: ds) []
            emit (.WordS (num_from_dec_string n)) (n.length + 1) rest
          else if d = 120 then
            let (n, rest) := read_while isHexDigit ds []
            emit (.WordS (num_from_hex_string n)) (n.length + 2) rest
          else emit .ErrorS 0 (d :: ds)
      else if c = 48 ∧ cs.head? = some 120 then
        let (n, rest) := read_while isHexDigit cs.tail []
        emit (.NumberS (Int.ofNat (num_from_hex_string n))) n.length rest
      else
        let (n, rest) := read_while isDigit cs []
        emit (.NumberS (Int.ofNat (num_from_dec_string (c :: n)))) n.length rest
    else if c = 126 ∧ cs.head?.any (fun d => decide (isDigit d)) then
      let (n, rest) := read_while isDigit cs []
      emit (.NumberS (-Int.ofNat (num_from_dec_string n))) (n.length + 1) rest
    else if c = 39 then
      let (n, rest) := read_while isAlphaNumPrime cs [c]
      emit (.OtherS n) (n.length - 1) rest
    else if c = 34 then
      let (s, stop, rest) := read_string cs [] (next_loc 1 loc)
      some (s, .Locs loc stop, rest)
    else if c = 42 ∧ cs.head? = some 41 then emit .ErrorS 2 cs.tail
    else if c = 35 ∧ cs.head? = some 34 then
      let (s, stop, rest) := read_string cs.tail [] (next_loc 2 loc)
      some (mkCharS s, .Locs loc stop, rest)
    else if c = 35 ∧ cs.head? = some 40 then
      let (s, stop, rest) := read_FFIcall cs.tail [] (next_loc 2 loc)
      some (s, .Locs loc stop, rest)
    else if c = 40 ∧ cs.head? = some 42 then
      match skip_comment cs.tail 0 (next_loc 2 loc) with
      | none => emit .ErrorS 2 []
      | some (rest, stop) =>
        if rest.length < (c :: cs).length then next_sym rest stop else none
    else if c = 95 then emit (.OtherS [95]) 0 cs
    else
      let (s, stop, rest) := read_Ident input loc []
      some (s, .Locs loc stop, rest)
termination_by input.length

/- HOL4: Definition init_loc_def:
   init_loc = POSN 0 0 -/
def init_loc : locn := .POSN 0 0

/- HOL4: Definition processIdent_def:
  processIdent s =
    case s of
       | "" => LexErrorT
       | c::s =>
           if isAlpha c then
             AlphaT (implode (c::s))
           else
             SymbolT (implode (c::s)) -/
def processIdent : string → token
  | [] => .LexErrorT
  | c :: cs => if isAlpha c then .AlphaT (.implode (c :: cs)) else .SymbolT (.implode (c :: cs))

/- HOL4: Definition get_token_def[nocompute]:
  get_token s =
    if s = "#" then HashT else
    if s = "(" then LparT else
    if s = ")" then RparT else
    if s = "*" then StarT else
    if s = "," then CommaT else
    if s = "->" then ArrowT else
    if s = "..." then DotsT else
    if s = ":" then ColonT else
    if s = ":>" then SealT else
    if s = ";" then SemicolonT else
    if s = "=" then EqualsT else
    if s = "=>" then DarrowT else
    if s = "[" then LbrackT else
    if s = "]" then RbrackT else
    if s = "_" then UnderbarT else
    if s = "{" then LbraceT else
    if s = "}" then RbraceT else
    if s = "|" then BarT else
    if s = "and" then AndT else
    if s = "andalso" then AndalsoT else
    if s = "as" then AsT else
    if s = "case" then CaseT else
    if s = "datatype" then DatatypeT else
    if s = "else" then ElseT else
    if s = "end" then EndT else
    if s = "eqtype" then EqtypeT else
    if s = "exception" then ExceptionT else
    if s = "fn" then FnT else
    if s = "fun" then FunT else
    if s = "handle" then HandleT else
    if s = "if" then IfT else
    if s = "in" then InT else
    if s = "include" then IncludeT else
    if s = "let" then LetT else
    if s = "local" then LocalT else
    if s = "of" then OfT else
    if s = "op" then OpT else
    if s = "open" then OpenT else
    if s = "orelse" then OrelseT else
    if s = "raise" then RaiseT else
    if s = "rec" then RecT else
    if s = "sharing" then SharingT else
    if s = "sig" then SigT else
    if s = "signature" then SignatureT else
    if s = "struct" then StructT else
    if s = "structure" then StructureT else
    if s = "then" then ThenT else
    if s = "type" then TypeT else
    if s = "val" then ValT else
    if s = "where" then WhereT else
    if s = "with" then WithT else
    if s = "withtype" then WithtypeT else
    if s <> "" /\ HD s = #"'" then TyvarT (implode s) else
    processIdent s -/
def get_token (s : string) : token :=
  let table : List (String × token) := [
    ("#", .HashT),
    ("(", .LparT),
    (")", .RparT),
    ("*", .StarT),
    (",", .CommaT),
    ("->", .ArrowT),
    ("...", .DotsT),
    (":", .ColonT),
    (":>", .SealT),
    (";", .SemicolonT),
    ("=", .EqualsT),
    ("=>", .DarrowT),
    ("[", .LbrackT),
    ("]", .RbrackT),
    ("_", .UnderbarT),
    ("{", .LbraceT),
    ("}", .RbraceT),
    ("|", .BarT),
    ("and", .AndT),
    ("andalso", .AndalsoT),
    ("as", .AsT),
    ("case", .CaseT),
    ("datatype", .DatatypeT),
    ("else", .ElseT),
    ("end", .EndT),
    ("eqtype", .EqtypeT),
    ("exception", .ExceptionT),
    ("fn", .FnT),
    ("fun", .FunT),
    ("handle", .HandleT),
    ("if", .IfT),
    ("in", .InT),
    ("include", .IncludeT),
    ("let", .LetT),
    ("local", .LocalT),
    ("of", .OfT),
    ("op", .OpT),
    ("open", .OpenT),
    ("orelse", .OrelseT),
    ("raise", .RaiseT),
    ("rec", .RecT),
    ("sharing", .SharingT),
    ("sig", .SigT),
    ("signature", .SignatureT),
    ("struct", .StructT),
    ("structure", .StructureT),
    ("then", .ThenT),
    ("type", .TypeT),
    ("val", .ValT),
    ("where", .WhereT),
    ("with", .WithT),
    ("withtype", .WithtypeT)]
  match table.find? (fun p => mlstring.explode (mlstring.ofString p.1) == s) with
  | some (_, t) => t
  | none => if s.head? = some 39 then .TyvarT (.implode s) else processIdent s

/- HOL4: Definition to_path_def:
  to_path [] = End ∧
  to_path (x::xs) = Mod x (to_path xs) -/
def to_path : List mlstring.mlstring → path
  | [] => .End
  | x :: xs => .Mod x (to_path xs)

/- HOL4: Definition token_of_sym_def:
  token_of_sym s =
    case s of
    | ErrorS    => LexErrorT
    | StringS s => StringT (implode s)
    | CharS c => CharT c
    | NumberS i => IntT i
    | WordS n => WordT n
    | LongS xs s => LongidT (to_path (MAP implode xs)) (implode s)
    | FFIS s => FFIT (implode s)
    | OtherS s  => get_token s -/
def token_of_sym : symbol → token
  | .ErrorS => .LexErrorT
  | .StringS s => .StringT (.implode s)
  | .CharS c => .CharT c
  | .NumberS i => .IntT i
  | .WordS n => .WordT n
  | .LongS xs s => .LongidT (to_path (xs.map mlstring.mlstring.implode)) (.implode s)
  | .FFIS s => .FFIT (.implode s)
  | .OtherS s => get_token s

/- HOL4: Definition next_token_def:
  next_token input loc =
    case next_sym input loc of
    | NONE => NONE
    | SOME (sym, locs, rest_of_input) =>
        SOME (token_of_sym sym, locs, rest_of_input) -/
noncomputable def next_token (input : string) (loc : locn) : Option (token × locs × string) :=
  (next_sym input loc).map fun (s, l, rest) => (token_of_sym s, l, rest)

/- HOL4: Definition lexer_fun_aux_def:
  lexer_fun_aux input loc =
    case next_token input loc of
    | NONE => []
    | SOME (token, Locs loc' loc'', rest_of_input) =>
        (token, Locs loc' loc'') ::
            lexer_fun_aux rest_of_input (next_loc 1 loc'') -/
noncomputable def lexer_fun_aux (input : string) (loc : locn) : List (token × locs) :=
  match next_token input loc with
  | none => []
  | some (t, .Locs a b, rest) =>
    (t, .Locs a b) :: (if rest.length < input.length then lexer_fun_aux rest (next_loc 1 b) else [])
termination_by input.length

/- HOL4: Definition lexer_fun_def:
  lexer_fun input = lexer_fun_aux input init_loc -/
noncomputable def lexer_fun (input : string) : List (token × locs) := lexer_fun_aux input init_loc

/- HOL4: Definition toplevel_semi_dex_def:
  (toplevel_semi_dex (i:num) (d:num) [] = NONE) /\
  (toplevel_semi_dex i d ((h,l)::t) =
    if h = SemicolonT /\ (d = 0) then SOME (i+1)
    else if h = LetT then toplevel_semi_dex (i + 1) (d + 1) t
    else if h = StructT then toplevel_semi_dex (i + 1) (d + 1) t
    else if h = SigT then toplevel_semi_dex (i + 1) (d + 1) t
    else if h = LparT then toplevel_semi_dex (i + 1) (d + 1) t
    else if h = EndT then toplevel_semi_dex (i + 1) (d - 1) t
    else if h = RparT then toplevel_semi_dex (i + 1) (d - 1) t
    else toplevel_semi_dex (i + 1) d t) -/
def toplevel_semi_dex (i d : Nat) : List (token × locs) → Option Nat
  | [] => none
  | (t, _) :: ts =>
    if t = .SemicolonT ∧ d = 0 then some (i + 1)
    else
      let depth := match t with
        | .LetT | .StructT | .SigT | .LparT => d + 1
        | .EndT | .RparT => d - 1
        | _ => d
      toplevel_semi_dex (i + 1) depth ts

/- HOL4: Definition split_top_level_semi_def:
  (split_top_level_semi toks =
   case toplevel_semi_dex 0 0 toks of
   | NONE => []
   | SOME i =>
       TAKE i toks :: split_top_level_semi (DROP i toks)) -/
def split_top_level_semi (xs : List (token × locs)) : List (List (token × locs)) :=
  match toplevel_semi_dex 0 0 xs with
  | none => []
  | some i => if i > 0 ∧ xs.length > 0 then xs.take i :: split_top_level_semi (xs.drop i) else []
termination_by xs.length
decreasing_by simp_wf; omega

/- HOL4: symbol_case_def
⊢ (∀a0 f f0 f1 f2 f3 f4 f5 v. symbol_CASE (StringS a0) f f0 f1 f2 f3 f4 f5 v = f a0) ∧
  (∀a0 f f0 f1 f2 f3 f4 f5 v. symbol_CASE (CharS a0) f f0 f1 f2 f3 f4 f5 v = f0 a0) ∧
  (∀a0 f f0 f1 f2 f3 f4 f5 v. symbol_CASE (NumberS a0) f f0 f1 f2 f3 f4 f5 v = f1 a0) ∧
  (∀a0 f f0 f1 f2 f3 f4 f5 v. symbol_CASE (WordS a0) f f0 f1 f2 f3 f4 f5 v = f2 a0) ∧
  (∀a0 a1 f f0 f1 f2 f3 f4 f5 v. symbol_CASE (LongS a0 a1) f f0 f1 f2 f3 f4 f5 v = f3 a0 a1) ∧
  (∀a0 f f0 f1 f2 f3 f4 f5 v. symbol_CASE (FFIS a0) f f0 f1 f2 f3 f4 f5 v = f4 a0) ∧
  (∀a0 f f0 f1 f2 f3 f4 f5 v. symbol_CASE (OtherS a0) f f0 f1 f2 f3 f4 f5 v = f5 a0) ∧
  ∀f f0 f1 f2 f3 f4 f5 v. symbol_CASE ErrorS f f0 f1 f2 f3 f4 f5 v = v -/
abbrev symbol_CASE {γ : Type w} := (@symbol.casesOn (fun _ => γ))

/- HOL4: symbol_size_def
⊢ (∀a0. symbol_size (StringS a0) = 1 + list_size char_size a0) ∧ (∀a0. symbol_size (CharS a0) = 1 + char_size a0) ∧
  (∀a0. symbol_size (NumberS a0) = 1) ∧ (∀a0. symbol_size (WordS a0) = 1 + a0) ∧
  (∀a0 a1. symbol_size (LongS a0 a1) = 1 + (list_size (list_size char_size) a0 + list_size char_size a1)) ∧
  (∀a0. symbol_size (FFIS a0) = 1 + list_size char_size a0) ∧
  (∀a0. symbol_size (OtherS a0) = 1 + list_size char_size a0) ∧ symbol_size ErrorS = 0 -/
def symbol_size : symbol → Nat
  | .StringS a0 => 1 + list.list_size string.char_size a0
  | .CharS a0 => 1 + string.char_size a0
  | .NumberS _ => 1
  | .WordS a0 => 1 + a0
  | .LongS a0 a1 => 1 + (list.list_size (list.list_size string.char_size) a0 + list.list_size string.char_size a1)
  | .FFIS a0 => 1 + list.list_size string.char_size a0
  | .OtherS a0 => 1 + list.list_size string.char_size a0
  | .ErrorS => 0

section

set_option maxRecDepth 2048

/- HOL4: lexer_fun$symbol_CONS takes the right-associated sum of constructor argument products. -/
abbrev symbolRep :=
  Sum string.string
    (Sum string.char
    (Sum Int
    (Sum Nat
    (Sum (List string.string × string.string)
    (Sum string.string
    (Sum string.string Unit))))))

/- HOL4: lexer_fun$symbol_CONS = symbol_ABS. -/
def symbol_CONS : symbolRep → lexer_fun.symbol
  | .inl (x0) => .StringS x0
  | .inr (.inl (x0)) => .CharS x0
  | .inr (.inr (.inl (x0))) => .NumberS x0
  | .inr (.inr (.inr (.inl (x0)))) => .WordS x0
  | .inr (.inr (.inr (.inr (.inl (x0, x1))))) => .LongS x0 x1
  | .inr (.inr (.inr (.inr (.inr (.inl (x0)))))) => .FFIS x0
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl (x0))))))) => .OtherS x0
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (()))))))) => .ErrorS

/- HOL4: lexer_fun$symbol_ABS is the abstraction in symbol_ABSREP. -/
abbrev symbol_ABS : symbolRep → lexer_fun.symbol := symbol_CONS

/- HOL4: lexer_fun$symbol_REP is the representation in symbol_ABSREP. -/
def symbol_REP : lexer_fun.symbol → symbolRep
  | .StringS x0 => .inl (x0)
  | .CharS x0 => .inr (.inl (x0))
  | .NumberS x0 => .inr (.inr (.inl (x0)))
  | .WordS x0 => .inr (.inr (.inr (.inl (x0))))
  | .LongS x0 x1 => .inr (.inr (.inr (.inr (.inl (x0, x1)))))
  | .FFIS x0 => .inr (.inr (.inr (.inr (.inr (.inl (x0))))))
  | .OtherS x0 => .inr (.inr (.inr (.inr (.inr (.inr (.inl (x0)))))))
  | .ErrorS => .inr (.inr (.inr (.inr (.inr (.inr (.inr (())))))))

end

/- HOL4: ∀cs s cs' s'.
       (read_while P cs s = (s',cs')) ⇒ STRLEN cs' <= STRLEN cs -/
theorem read_while_thm (P : char → Prop) :
    ∀ cs s cs' s', read_while P cs s = (s', cs') → cs'.length ≤ cs.length := by sorry

/- HOL4: ∀str0 c str.
    read_char_as_3digits str0 = SOME (c, str) ⇒
    LENGTH str0 = LENGTH str + 3 -/
theorem read_char_as_3digits_reduces :
    ∀ str0 c str, read_char_as_3digits str0 = some (c, str) → str0.length = str.length + 3 := by sorry

/- HOL4: ∀s t l l' x1 x2. (read_string s t l = (x1, l', x2)) ⇒
                   (LENGTH x2 <= LENGTH s + LENGTH t) -/
theorem read_string_thm :
    ∀ s t l l' x1 x2, read_string s t l = (x1, l', x2) → x2.length ≤ s.length + t.length := by sorry

/- HOL4: ∀xs d l l' str. (skip_comment xs d l = SOME (str, l')) ⇒ LENGTH str <= LENGTH xs -/
theorem skip_comment_thm :
    ∀ xs d l l' str, skip_comment xs d l = some (str, l') → str.length ≤ xs.length := by sorry

/- HOL4: ∀s0 a l0 t l s.
     read_FFIcall s0 a l0 = (t, l, s) ⇒ LENGTH s < LENGTH s0 + 1 -/
theorem read_FFIcall_reduces_input :
    ∀ s0 a l0 t l s, read_FFIcall s0 a l0 = (t, l, s) → s.length < s0.length + 1 := by sorry

/- HOL4: ∀s0 a l0 t l s.
    read_REPLcommand s0 a l0 = (t, l, s) ⇒ LENGTH s < LENGTH s0 + 1 -/
theorem read_REPLcommand_reduces_input :
    ∀ s0 a l0 t l s, read_REPLcommand s0 a l0 = (t, l, s) → s.length < s0.length + 1 := by sorry

/- HOL4: ((let (x,y) = z a in f x y) = P a) = (let (x,y) = z a in (f x y = P a)) -/
theorem lem1 {α : Type u} {β : Type v} {γ : Type w} {δ : Type x}
    [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ]
    (z : α → β × γ) (a : α) (f : β → γ → δ) (P : α → δ) :
    ((let (x, y) := z a; f x y) = P a) ↔ (let (x, y) := z a; f x y = P a) := by sorry

/- HOL4: ((let (x,y) = z a in f x y) ⇒ P a) = (let (x,y) = z a in (f x y ⇒ P a)) -/
theorem lem2 {α : Type u} {β : Type v} {γ : Type w} [Nonempty α] [Nonempty β] [Nonempty γ]
    (z : α → β × γ) (a : α) (f : β → γ → Prop) (P : α → Prop) :
    ((let (x, y) := z a; f x y) → P a) ↔ (let (x, y) := z a; f x y → P a) := by sorry

/- HOL4: ∀P s. read_while P "" s = (IMPLODE (REVERSE s),"") -/
theorem read_while_EMPTY :
    ∀ P s, read_while P [] s = (s.reverse, []) := by sorry

/- HOL4: (n ≠ [] ⇔ ∃h t. n = h :: t) ∧
  (list_CASE n F P ⇔ ∃h t. n = h :: t ∧ P h t) -/
theorem NOT_NIL_EXISTS_CONS {α : Type u} [Nonempty α] (n : List α) (P : α → List α → Prop) :
    (n ≠ [] ↔ ∃ h t, n = h :: t) ∧
    (list.list_CASE n False P ↔ ∃ h t, n = h :: t ∧ P h t) := by sorry

/- HOL4: ∀xs l acc s loc rest.
    read_Ident xs l acc = (s,loc,rest) ⇒
    if xs = [] then rest = [] else LENGTH rest < LENGTH xs -/
theorem read_Ident_LESS :
    ∀ xs l acc s loc rest, read_Ident xs l acc = (s, loc, rest) →
      if xs = [] then rest = [] else rest.length < xs.length := by sorry

/- HOL4: ∀input l s l' rest.
    next_sym input l = SOME (s, l', rest) ⇒
    LENGTH rest < LENGTH input -/
theorem next_sym_LESS :
    ∀ input l s l' rest, next_sym input l = some (s, l', rest) → rest.length < input.length := by sorry

/- HOL4: ∀s l l' rest input. (next_token input l = SOME (s, l', rest)) ⇒
                   LENGTH rest < LENGTH input -/
theorem next_token_LESS :
    ∀ s l l' rest input, next_token input l = some (s, l', rest) → rest.length < input.length := by sorry

/- HOL4: ∀i d toks j. (toplevel_semi_dex i d toks = SOME j) ⇒ 0 < j -/
theorem toplevel_semi_dex_non0 {α : Type u} [Nonempty α] :
    ∀ i d (toks : List (token × α)) j,
      toplevel_semi_dex i d (toks.map (fun p => (p.1, locs.Locs locn.UNKNOWNpt locn.UNKNOWNpt))) =
        some j → 0 < j := by sorry

end lexer_fun
