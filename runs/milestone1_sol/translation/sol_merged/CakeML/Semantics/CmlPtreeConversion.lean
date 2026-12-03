import CakeML.Semantics.Gram
import CakeML.Semantics.TokenUtils
import CakeML.Semantics.Ast

namespace cmlPtreeConversion

open gram gram.MMLnonT ast tokens tokenUtils finite_map
open «namespace» (id)
open mlstring (ofString explode)

/- HOL4: Datatype:
  PCstate0 = <| fixities : mlstring |-> num option ;
                ctr_arities : (mlstring, mlstring) id |-> num |>
End -/
structure PCstate0 where
  fixities : fmap mlstring.mlstring (Option Nat)
  ctr_arities : fmap (id mlstring.mlstring mlstring.mlstring) Nat

/- HOL4: Type M = ``:PCstate0 list -> ('a # PCstate0 list) option`` -/
abbrev M (α : Type u) := List PCstate0 → Option (α × List PCstate0)

/- HOL4: Definition to_locs_def:
  to_locs (location$Locs (POSN r1 c1) (POSN r2 c2)) =
    ast$Locs (&r1,&c1) (&r2,&c2) ∧
  to_locs _ = NoLocs
End -/
def to_locs : location.locs → ast.locs
  | .Locs (.POSN r₁ c₁) (.POSN r₂ c₂) =>
    .Locs (Int.ofNat r₁, Int.ofNat c₁) (Int.ofNat r₂, Int.ofNat c₂)
  | _ => .NoLocs

/- HOL4: Definition empty_PCstate0_def:
  empty_PCstate0 = <| fixities := FEMPTY ; ctr_arities := FEMPTY |>
End -/
def empty_PCstate0 : PCstate0 := ⟨FEMPTY, FEMPTY⟩

/- HOL4: Definition mpushPC_scope_def:
  mpushPC_scope : unit M = λpcs. SOME ((), empty_PCstate0 :: pcs)
End -/
def mpushPC_scope : M Unit := fun pcs => some ((), empty_PCstate0 :: pcs)

/- HOL4: Definition fixity_lookup_def:
  fixity_lookup nm pcs =
    case pcs of
        [] => NONE
      | pc0 :: rest =>
          case FLOOKUP pc0.fixities nm of
              NONE => fixity_lookup nm rest
            | SOME NONE => NONE
            | SOME r => r
End -/
def fixity_lookup (nm : mlstring.mlstring) : List PCstate0 → Option Nat
  | [] => none
  | pc :: rest =>
    match FLOOKUP pc.fixities nm with
    | none => fixity_lookup nm rest
    | some fixity => fixity

/- HOL4: Definition mfixity_lookup_def:
  mfixity_lookup nm : num M =
    λpcs. OPTION_MAP (λr. (r, pcs)) (fixity_lookup nm pcs)
End -/
def mfixity_lookup (nm : mlstring.mlstring) : M Nat :=
  fun pcs => (fixity_lookup nm pcs).map (fun r => (r, pcs))

/- HOL4: Definition mFUPD_HD_def:
  mFUPD_HD f pcs =
    case pcs of
        [] => NONE
      | h :: t => SOME((), f h :: t)
End -/
def mFUPD_HD (f : PCstate0 → PCstate0) : M Unit
  | [] => none
  | pc :: rest => some ((), f pc :: rest)

/- HOL4: Definition msetfix_def:
  msetfix nm fix : unit M =
    mFUPD_HD (λs0. s0 with fixities updated_by (λfm. fm |+ (nm, fix)))
End -/
noncomputable def msetfix (nm : mlstring.mlstring) (fix : Option Nat) : M Unit :=
  mFUPD_HD fun pc => { pc with fixities := FUPDATE pc.fixities (nm, fix) }

/- HOL4: Definition mpop_anonscope_def:
  mpopscope : unit M = λpcs.
    case pcs of
      [] => NONE
    | _ :: t => SOME((), t)
End -/
def mpopscope : M Unit
  | [] => none
  | _ :: rest => some ((), rest)

/- HOL4: Definition mpop_namedscope_def:
  mpop_namedscope (s : mlstring) : unit M = λpcs.
    case pcs of
      [] => NONE
    | [_] => NONE
    | curr :: next :: rest => SOME((), next :: rest)
End -/
def mpop_namedscope (_ : mlstring.mlstring) : M Unit
  | _ :: next :: rest => some ((), next :: rest)
  | _ => none

/- HOL4: Definition ifM_def:
  ifM bM tM eM =
    do
       b <- bM;
       if b then tM else eM
    od
End -/
def ifM (b : Option Bool) (yes no : Option α) : Option α :=
  b.bind fun x => if x then yes else no

/- HOL4: Definition mk_binop_def:
  mk_binop a_op a1 a2 =
    if a_op = Short «::» then Con (SOME (Short «::»)) [a1; a2]
    else App Opapp [App Opapp [Var a_op; a1]; a2]
End -/
def mk_binop (o : id modN varN) (x y : exp) : exp :=
  if o = .Short (ofString "::") then .Con (some o) [x, y]
  else .App .Opapp [.App .Opapp [.Ident o, x], y]

private def leafToken (p : mlptree) : Option tokens.token := (destLf p).bind destTOK

/- HOL4: Definition tokcheck_def:
  tokcheck pt tok <=> (destTOK ' (destLf pt) = SOME tok)
End -/
def tokcheck (p : mlptree) (tk : tokens.token) : Prop := leafToken p = some tk

instance (p : mlptree) (tk : tokens.token) : Decidable (tokcheck p tk) :=
  inferInstanceAs (Decidable (leafToken p = some tk))

private noncomputable def checked (p : Prop) : Option Unit := by
  classical
  exact if p then some () else none

/- HOL4: Definition ptree_UQTyop_def:
  ptree_UQTyop (Lf _) = NONE ∧
  ptree_UQTyop (Nd nt args) =
    if FST nt <> mkNT nUQTyOp then NONE
    else
      case args of
          [pt] =>
          do
            lf <- destLf pt;
            tk <- destTOK lf;
            destSymbolT tk ++ destAlphaT tk
          od
        | _ => NONE
End -/
def ptree_UQTyop : mlptree → Option typeN
  | .Nd (nt, _) [p] => do
    if nt != mkNT nUQTyOp then none else
      let tk ← leafToken p
      destSymbolT tk <|> destAlphaT tk
  | _ => none

/- HOL4: Definition ptree_TyvarN_def:
  ptree_TyvarN (Lf _) = NONE ∧
  ptree_TyvarN (Nd nt args) =
    if FST nt <> mkNT nTyvarN then NONE
    else
      case args of
          [tyv] => destTyvarPT tyv
        | _ => NONE
End -/
def ptree_TyvarN : mlptree → Option tvarN
  | .Nd (nt, _) [p] => if nt = mkNT nTyvarN then destTyvarPT p else none
  | _ => none

/- HOL4: Definition Long_Short_def:
  Long_Short End (s: mlstring) = Short s ∧
  Long_Short (Mod x xs) s = Long x (Long_Short xs s)
End -/
def Long_Short : tokens.path → mlstring.mlstring → id mlstring.mlstring mlstring.mlstring
  | .End, s => .Short s
  | .Mod m rest, s => .Long m (Long_Short rest s)

/- HOL4: Definition ptree_Tyop_def:
  ptree_Tyop (Lf _) = NONE ∧
  ptree_Tyop (Nd nt args) =
    if FST nt <> mkNT nTyOp then NONE
    else
      case args of
          [pt] =>
          do
            (xs,s) <- destLongidT ' (destTOK ' (destLf pt));
            SOME(Long_Short xs s)
          od ++
          do
            nm <- ptree_UQTyop pt;
            SOME(Short nm)
          od
        | _ => NONE
End -/
def ptree_Tyop : mlptree → Option (id modN typeN)
  | .Nd (nt, _) [p] =>
    if nt != mkNT nTyOp then none else
      (do
        let (xs, s) ← (leafToken p).bind destLongidT
        some (Long_Short xs s)) <|> (ptree_UQTyop p).map id.Short
  | _ => none

/- HOL4: Definition tokcheckl_def:
  tokcheckl pts toks <=>
    case (pts,toks) of
      ([],[]) => T
    | (pt::prest, tok::tokrest) => tokcheck pt tok ∧ tokcheckl prest tokrest
    | _ => F
End -/
def tokcheckl : List mlptree → List tokens.token → Prop
  | [], [] => True
  | p :: ps, t :: ts => tokcheck p t ∧ tokcheckl ps ts
  | _, _ => False

noncomputable instance (ps : List mlptree) (ts : List tokens.token) : Decidable (tokcheckl ps ts) := by
  induction ps generalizing ts with
  | nil => cases ts <;> simp [tokcheckl] <;> infer_instance
  | cons p ps ih =>
    cases ts with
    | nil => exact isFalse id
    | cons t ts =>
      letI := ih ts
      exact inferInstanceAs (Decidable (tokcheck p t ∧ tokcheckl ps ts))

/- HOL4: Definition ptree_linfix_def:
  ptree_linfix topnt opn elnt (pt : mlptree) =
    case pt of
        Lf _ => NONE
      | Nd nt args =>
        if FST nt = mkNT topnt then
          case args of
              [pt] => do e <- elnt pt; SOME [e] od
            | [x; op_pt; pt] => do
                assert(tokcheck op_pt opn);
                front <- ptree_linfix topnt opn elnt x;
                last <- elnt pt;
                SOME(front ++ [last])
              od
            | _ => NONE
        else NONE
End -/
noncomputable def ptree_linfix (topnt : MMLnonT) (opn : tokens.token)
    (elnt : mlptree → Option α) (p : mlptree) : Option (List α) :=
  match p with
  | .Nd (nt, _) [x] => if nt = mkNT topnt then (elnt x).map (fun a => [a]) else none
  | .Nd (nt, _) [x, sep, last] => do
    checked (nt = mkNT topnt ∧ tokcheck sep opn)
    let front ← ptree_linfix topnt opn elnt x
    let a ← elnt last
    some (front ++ [a])
  | _ => none
termination_by sizeOf p

/- HOL4: Definition tuplify_def:
  tuplify [] = NONE ∧
  tuplify [ty] = SOME ty ∧
  tuplify tys = SOME(Attup tys)
End -/
def tuplify : List ast_t → Option ast_t
  | [] => none
  | [ty] => some ty
  | tys => some (.Attup tys)

/- HOL4: Definition ptree_Type_def:
  (ptree_Type nt (Lf _) : ast_t option = NONE) ∧
  (ptree_Type nm (Nd nt args) =
     if FST nt <> mkNT nm then NONE
     else if nm = nType then
       case args of
          [dt] =>
          do
            tys <- ptree_PType dt;
            tuplify tys
          od
        | [dt;arrowt;rt] =>
              do
                assert(tokcheck arrowt ArrowT);
                dtys <- ptree_PType dt;
                dty <- tuplify dtys;
                rty <- ptree_Type nType rt;
                SOME(Atfun dty rty)
              od
            | _ => NONE
     else if nm = nDType then
       case args of
           [pt] => ptree_Type nTbase pt
         | [dt; opn] => do
                          dty <- ptree_Type nDType dt;
                          opname <- ptree_Tyop opn;
                          SOME(Atapp [dty] opname)
                        od
         | _ => NONE
     else if nm = nTbase then
       case args of
           [pt] =>
                OPTION_MAP Atvar (destTyvarPT pt) ++
                OPTION_MAP (Atapp []) (ptree_Tyop pt)
         | [lpart; t; rpart] =>
              do
                assert(tokcheck lpart LparT ∧ tokcheck rpart RparT);
                ptree_Type nType t
              od
         | [lpart; tl; rpart; opn] =>
           do
              assert(tokcheck lpart LparT ∧ tokcheck rpart RparT);
              tylist <- ptree_Typelist2 tl;
              opname <- ptree_Tyop opn;
              SOME(Atapp tylist opname)
           od
         | _ => NONE
     else NONE) ∧
  (ptree_Typelist2 ptree : ast_t list option =
     case ptree of
       Lf _ => NONE
     | Nd nt args =>
       if FST nt <> mkNT nTypeList2 then NONE
       else
         case args of
           | [dt; commat; tl'] =>
             do
               assert(tokcheck commat CommaT);
               ty <- ptree_Type nType dt;
               tylist <- ptree_TypeList1 tl';
               SOME(ty::tylist)
             od
           | _ => NONE) ∧
  (ptree_TypeList1 ptree : ast_t list option =
    case ptree of
        Lf _ => NONE
      | Nd nt args =>
        if FST nt <> mkNT nTypeList1 then NONE
        else
          case args of
              [dt] =>
              do
                ty <- ptree_Type nType dt;
                SOME([ty])
              od
            | [dt; commat; tl] =>
              do
                assert(tokcheck commat CommaT);
                ty <- ptree_Type nType dt;
                tl <- ptree_TypeList1 tl;
                SOME(ty::tl)
              od
            | _ => NONE) ∧
  (ptree_PType ptree : ast_t list option =
     case ptree of
         Lf _ => NONE
       | Nd nt args =>
         if FST nt <> mkNT nPType then NONE
         else
           case args of
               [dty_pt] =>
               do
                 dty <- ptree_Type nDType dty_pt;
                 SOME [dty]
               od
             | [dty_pt; st; pty_pt] =>
               do
                 assert (tokcheck st StarT);
                 dty <- ptree_Type nDType dty_pt;
                 ptys <- ptree_PType pty_pt;
                 SOME(dty::ptys)
               od
             | _ => NONE)
End -/
mutual
  noncomputable def ptree_Type (nm : MMLnonT) (p : mlptree) : Option ast_t :=
    match p with
    | .Lf _ => none
    | .Nd (nt, _) args =>
      if nt ≠ mkNT nm then none else
        match nm, args with
        | .nType, [dt] => (ptree_PType dt).bind tuplify
        | .nType, [dt, arrow, rt] => do
          checked (tokcheck arrow .ArrowT)
          let d ← (ptree_PType dt).bind tuplify
          let r ← ptree_Type .nType rt
          some (.Atfun d r)
        | .nDType, [t] => ptree_Type .nTbase t
        | .nDType, [dt, o] => do
          let t ← ptree_Type .nDType dt
          let name ← ptree_Tyop o
          some (.Atapp [t] name)
        | .nTbase, [t] =>
          (destTyvarPT t).map ast_t.Atvar <|> (ptree_Tyop t).map (ast_t.Atapp [])
        | .nTbase, [lp, t, rp] => do
          checked (tokcheck lp .LparT ∧ tokcheck rp .RparT)
          ptree_Type .nType t
        | .nTbase, [lp, tl, rp, o] => do
          checked (tokcheck lp .LparT ∧ tokcheck rp .RparT)
          let ts ← ptree_Typelist2 tl
          let name ← ptree_Tyop o
          some (.Atapp ts name)
        | _, _ => none
  termination_by sizeOf p

  noncomputable def ptree_Typelist2 (p : mlptree) : Option (List ast_t) :=
    match p with
    | .Nd (nt, _) [dt, comma, rest] => do
      checked (nt = mkNT nTypeList2 ∧ tokcheck comma .CommaT)
      let ty ← ptree_Type .nType dt
      let ts ← ptree_TypeList1 rest
      some (ty :: ts)
    | _ => none
  termination_by sizeOf p

  noncomputable def ptree_TypeList1 (p : mlptree) : Option (List ast_t) :=
    match p with
    | .Nd (nt, _) [dt] => do
      checked (nt = mkNT nTypeList1)
      let ty ← ptree_Type .nType dt
      some [ty]
    | .Nd (nt, _) [dt, comma, rest] => do
      checked (nt = mkNT nTypeList1 ∧ tokcheck comma .CommaT)
      let ty ← ptree_Type .nType dt
      let ts ← ptree_TypeList1 rest
      some (ty :: ts)
    | _ => none
  termination_by sizeOf p

  noncomputable def ptree_PType (p : mlptree) : Option (List ast_t) :=
    match p with
    | .Nd (nt, _) [dt] => do
      checked (nt = mkNT nPType)
      let ty ← ptree_Type .nDType dt
      some [ty]
    | .Nd (nt, _) [dt, star, rest] => do
      checked (nt = mkNT nPType ∧ tokcheck star .StarT)
      let ty ← ptree_Type .nDType dt
      let ts ← ptree_PType rest
      some (ty :: ts)
    | _ => none
  termination_by sizeOf p
end

/- HOL4: Definition ptree_TypeName_def:
  ptree_TypeName ptree : (tvarN list # typeN) option =
    case ptree of
      Lf _ => NONE
    | Nd nt args =>
      if FST nt = mkNT nTypeName then
        case args of
          [opt] => do opn <- ptree_UQTyop opt ; SOME([], opn) od
        | [sym; opt] => do tyvn <- destTyvarPT sym ;
                           opn <- ptree_UQTyop opt ;
                           return ([tyvn], opn)
                        od
        | [lp; tyvl; rp; opt] =>
          do
            assert (tokcheck lp LparT ∧ tokcheck rp RparT);
            tyvnms <- ptree_linfix nTyVarList CommaT ptree_TyvarN tyvl;
            opn <- ptree_UQTyop opt;
            return(tyvnms, opn)
          od
        | _ => NONE
      else NONE
End -/
noncomputable def ptree_TypeName : mlptree → Option (List tvarN × typeN)
  | .Nd (nt, _) args => do
    checked (nt = mkNT nTypeName)
    match args with
    | [o] => (ptree_UQTyop o).map (fun name => ([], name))
    | [v, o] => do
      let v ← destTyvarPT v
      let name ← ptree_UQTyop o
      some ([v], name)
    | [lp, vl, rp, o] => do
      checked (tokcheck lp .LparT ∧ tokcheck rp .RparT)
      let vs ← ptree_linfix .nTyVarList .CommaT ptree_TyvarN vl
      let name ← ptree_UQTyop o
      some (vs, name)
    | _ => none
  | _ => none

/- HOL4: Definition ptree_UQConstructorName_def:
  ptree_UQConstructorName (Lf _) = NONE ∧
  ptree_UQConstructorName (Nd nm args) =
    if FST nm <> mkNT nUQConstructorName then NONE
    else
      case args of
          [pt] => destAlphaT ' (destTOK ' (destLf pt))
        | _ => NONE
End -/
def ptree_UQConstructorName : mlptree → Option conN
  | .Nd (nt, _) [p] =>
    if nt = mkNT nUQConstructorName then (leafToken p).bind destAlphaT else none
  | _ => none

/- HOL4: Definition ptree_ConstructorName_def:
  ptree_ConstructorName ast =
    case ast of
        Lf _ => NONE
      | Nd nt args =>
        if FST nt <> mkNT nConstructorName then NONE
        else
          case args of
              [pt] =>
              do
                s <- ptree_UQConstructorName pt;
                SOME (Short s)
              od ++
              do
                (xs,s) <- destLongidT ' (destTOK ' (destLf pt));
                SOME (Long_Short xs s)
              od
            | _ => NONE
End -/
def ptree_ConstructorName : mlptree → Option (id modN conN)
  | .Nd (nt, _) [p] =>
    if nt ≠ mkNT nConstructorName then none else
      (ptree_UQConstructorName p).map id.Short <|> (do
        let (xs, s) ← (leafToken p).bind destLongidT
        some (Long_Short xs s))
  | _ => none

/- HOL4: Definition detuplify_def:
  detuplify (Attup args) = args ∧
  detuplify ty = [ty]
End -/
def detuplify : ast_t → List ast_t
  | .Attup args => args
  | ty => [ty]

/- HOL4: Definition ptree_PTbase_def:
  ptree_PTbase ast =
    case ast of
        Lf _ => fail
      | Nd nt args =>
        if FST nt = mkNT nPTbase then
          case args of
              [pt] =>
                OPTION_MAP Atvar (destTyvarPT pt) ++
                OPTION_MAP (Atapp []) (ptree_Tyop pt)
            | [lpart; t; rpart] =>
              do
                assert(tokcheck lpart LparT ∧ tokcheck rpart RparT);
                ptree_Type nType t
              od
            | _ => fail
        else fail
End -/
noncomputable def ptree_PTbase : mlptree → Option ast_t
  | .Nd (nt, _) args => do
    checked (nt = mkNT nPTbase)
    match args with
    | [p] => (destTyvarPT p).map ast_t.Atvar <|> (ptree_Tyop p).map (ast_t.Atapp [])
    | [lp, t, rp] => do
      checked (tokcheck lp .LparT ∧ tokcheck rp .RparT)
      ptree_Type .nType t
    | _ => none
  | _ => none

/- HOL4: Definition ptree_TbaseList_def:
  ptree_TbaseList ast =
    case ast of
        Lf _ => fail
      | Nd nt args =>
        if FST nt = mkNT nTbaseList then
          case args of
              [] => return []
            | [ptb_pt;rest_pt] => do
                b <- ptree_PTbase ptb_pt ;
                rest <- ptree_TbaseList rest_pt ;
                return (b::rest)
              od
            | _ => fail
        else fail
End -/
noncomputable def ptree_TbaseList (p : mlptree) : Option (List ast_t) :=
  match p with
  | .Nd (nt, _) [] => if nt = mkNT nTbaseList then some [] else none
  | .Nd (nt, _) [b, rest] => do
    checked (nt = mkNT nTbaseList)
    let ty ← ptree_PTbase b
    let ts ← ptree_TbaseList rest
    some (ty :: ts)
  | _ => none
termination_by sizeOf p

/- HOL4: Definition ptree_Dconstructor_def:
  ptree_Dconstructor ast =
    case ast of
        Lf x => NONE
      | Nd nt args =>
        if FST nt = mkNT nDconstructor then
          case args of
              [] => NONE
            | t::ts =>
              do
                 cname <- ptree_UQConstructorName t;
                 types <- case ts of
                               [blist] =>
                               do
                                 args <- ptree_TbaseList blist ;
                                 return args
                               od
                             | _ => NONE;
                 SOME(cname, types)
              od
        else NONE
End -/
noncomputable def ptree_Dconstructor : mlptree → Option (conN × List ast_t)
  | .Nd (nt, _) [c, blist] => do
    checked (nt = mkNT nDconstructor)
    let name ← ptree_UQConstructorName c
    let ts ← ptree_TbaseList blist
    some (name, ts)
  | _ => none

/- HOL4: Definition ptree_DtypeDecl_def:
  ptree_DtypeDecl (pt : mlptree) =
    case pt of
        Lf _ => NONE
      | Nd nt args =>
        if FST nt = mkNT nDtypeDecl then
          case args of
              [tynm_pt; eqt; dtc_pt] => do
                assert(tokcheck eqt EqualsT);
                tynm <- ptree_TypeName tynm_pt;
                dtc <- ptree_linfix nDtypeCons BarT ptree_Dconstructor dtc_pt;
                SOME(FST tynm,SND tynm,dtc)
              od
            | _ => NONE
        else NONE
End -/
noncomputable def ptree_DtypeDecl : mlptree → Option (List tvarN × typeN × List (conN × List ast_t))
  | .Nd (nt, _) [n, eq, cs] => do
    checked (nt = mkNT nDtypeDecl ∧ tokcheck eq .EqualsT)
    let (vars, name) ← ptree_TypeName n
    let constructors ← ptree_linfix .nDtypeCons .BarT ptree_Dconstructor cs
    some (vars, name, constructors)
  | _ => none

/- HOL4: Definition ptree_TypeDec_def:
  ptree_TypeDec ptree : type_def option =
    case ptree of
      Lf _ => NONE
    | Nd nt args =>
      if FST nt = mkNT nTypeDec then
        case args of
            [datatype_pt; pt] => do
              assert(tokcheck datatype_pt DatatypeT);
              ptree_linfix nDtypeDecls AndT ptree_DtypeDecl pt
            od
          | _ => NONE
      else NONE
End -/
noncomputable def ptree_TypeDec : mlptree → Option type_def
  | .Nd (nt, _) [kw, p] => do
    checked (nt = mkNT nTypeDec ∧ tokcheck kw .DatatypeT)
    ptree_linfix .nDtypeDecls .AndT ptree_DtypeDecl p
  | _ => none

/- HOL4: Definition ptree_TypeAbbrevDec_def:
  ptree_TypeAbbrevDec ptree : dec option =
    case ptree of
      Lf _ => NONE
    | Nd nt args =>
      if FST nt = mkNT nTypeAbbrevDec then
        case args of
          [typetok; tynm ; eqtok ; typ_pt] => do
            assert(tokcheck typetok TypeT ∧ tokcheck eqtok EqualsT) ;
            (vars, nm) <- ptree_TypeName tynm;
            typ <- ptree_Type nType typ_pt;
            SOME(Dtabbrev (to_locs (SND nt)) vars nm typ)
          od
        | _ => NONE
      else NONE
End -/
noncomputable def ptree_TypeAbbrevDec : mlptree → Option dec
  | .Nd (nt, loc) [kw, n, eq, p] => do
    checked (nt = mkNT nTypeAbbrevDec ∧ tokcheck kw .TypeT ∧ tokcheck eq .EqualsT)
    let (vars, name) ← ptree_TypeName n
    let ty ← ptree_Type .nType p
    some (.Dtabbrev (to_locs loc) vars name ty)
  | _ => none


/- HOL4: Definition singleSymP_def:
  singleSymP P [pt] = do s <- destSymbolT ' (destTOK ' (destLf pt)) ;
                        assert (P s);
                        return (Short s)
                     od ∧
  singleSymP _ _ = NONE
End -/
noncomputable def singleSymP (p : mlstring.mlstring → Prop) :
    List mlptree → Option (id modN varN)
  | [t] => do
    let s ← (leafToken t).bind destSymbolT
    checked (p s)
    some (.Short s)
  | _ => none

/- HOL4: Definition ptree_Op_def:
  ptree_Op (Lf _) = NONE ∧
  ptree_Op (Nd nt subs) =
    if FST nt = mkNT nMultOps then
      if tokcheckl subs [StarT] then SOME (Short «*»)
      else if tokcheckl subs [AlphaT «mod»] then SOME (Short «mod»)
      else if tokcheckl subs [AlphaT «div»] then SOME (Short «div»)
      else singleSymP (validMultSym ∘ explode) subs
    else if FST nt = mkNT nAddOps then singleSymP (validAddSym ∘ explode) subs
    else if FST nt = mkNT nListOps then singleSymP (validListSym ∘ explode) subs
    else if FST nt = mkNT nRelOps then
      singleSymP (validRelSym ∘ explode) subs ++
      do assert(tokcheckl subs [EqualsT]); return(Short «=») od
    else if FST nt = mkNT nCompOps then
      if tokcheckl subs [SymbolT «:=»] then SOME (Short «:=»)
      else if tokcheckl subs [AlphaT «o»] then SOME (Short «o»)
      else NONE
    else NONE
End -/
noncomputable def ptree_Op : mlptree → Option (id modN varN)
  | .Lf _ => none
  | .Nd (nt, _) ts =>
    let opName := fun s => some (id.Short (ofString s))
    match nt with
    | .inl .nMultOps =>
      if tokcheckl ts [.StarT] then opName "*"
      else if tokcheckl ts [.AlphaT (ofString "mod")] then opName "mod"
      else if tokcheckl ts [.AlphaT (ofString "div")] then opName "div"
      else singleSymP (validMultSym ∘ explode) ts
    | .inl .nAddOps => singleSymP (validAddSym ∘ explode) ts
    | .inl .nListOps => singleSymP (validListSym ∘ explode) ts
    | .inl .nRelOps => singleSymP (validRelSym ∘ explode) ts <|>
        (if tokcheckl ts [.EqualsT] then opName "=" else none)
    | .inl .nCompOps =>
      if tokcheckl ts [.SymbolT (ofString ":=")] then opName ":="
      else if tokcheckl ts [.AlphaT (ofString "o")] then opName "o"
      else none
    | _ => none

/- HOL4: Definition ptree_V_def:
  ptree_V (Lf _) = NONE ∧
  ptree_V (Nd nt subs) =
       do
         assert (FST nt = mkNT nV) ;
         case subs of
            [pt] => do t <- destTOK ' (destLf pt) ;
                       destAlphaT t ++ destSymbolT t
                    od
          | _ => NONE
       od
End -/
def ptree_V : mlptree → Option varN
  | .Nd (nt, _) [p] => do
    if nt ≠ mkNT nV then none else
      let tk ← leafToken p
      destAlphaT tk <|> destSymbolT tk
  | _ => none

/- HOL4: Definition ptree_FQV_def:
  ptree_FQV (Lf _) = NONE ∧
  ptree_FQV (Nd nt args) =
    if FST nt <> mkNT nFQV then NONE
    else
      case args of
          [pt] => OPTION_MAP Short (ptree_V pt) ++
                  do
                    (xs,s) <- destLongidT ' (destTOK ' (destLf pt));
                    SOME(Long_Short xs s)
                  od
        | _ => NONE
End -/
def ptree_FQV : mlptree → Option (id modN varN)
  | .Nd (nt, _) [p] =>
    if nt ≠ mkNT nFQV then none else
      (ptree_V p).map id.Short <|> (do
        let (xs, s) ← (leafToken p).bind destLongidT
        some (Long_Short xs s))
  | _ => none

/- HOL4: Definition isSymbolicConstructor_def:
  isSymbolicConstructor s =
    return (s = "::")
End -/
def isSymbolicConstructor (s : string.string) : Option Bool :=
  some (decide (s = explode (ofString "::")))

/- HOL4: Definition isConstructor_def:
  isConstructor s =
    do
      ifM (isSymbolicConstructor s)
        (return T)
        (return (case oHD s of NONE => F | SOME c => isAlpha c ∧ isUpper c))
    od
End -/
def isConstructor (s : string.string) : Option Bool :=
  ifM (isSymbolicConstructor s) (some true) (some (match s.head? with
    | none => false
    | some c => decide (string.isAlpha c ∧ string.isUpper c)))

/- HOL4: Definition EtoPat_def:
  (EtoPat (Con x args) = if NULL args then SOME (Pcon x []) else NONE) ∧
  (EtoPat (Var (Short n)) = SOME (Pvar n)) ∧
  (EtoPat (Var (Long str n)) = SOME (Pcon (SOME (Long str n)) [])) ∧
  (EtoPat _ = NONE)
End -/
def EtoPat : exp → Option pat
  | .Con name [] => some (.Pcon name [])
  | .Ident (.Short n) => some (.Pvar n)
  | .Ident (.Long m n) => some (.Pcon (some (.Long m n)) [])
  | _ => none

/- HOL4: Definition ptree_OpID_def:
  ptree_OpID (Lf _) = NONE ∧
  ptree_OpID (Nd nt subs) =
    if FST nt ≠ mkNT nOpID then NONE
    else
      case subs of
          [Lf (TK tk, _)] =>
          do
              s <- destAlphaT tk ;
              ifM (isConstructor (explode s))
                  (return (Con (SOME (Short s)) []))
                  (return (Var (Short s)))
          od ++
          do
              s <- destSymbolT tk ;
              ifM (isSymbolicConstructor (explode s))
                  (return (Con (SOME (Short s)) []))
                  (return (Var (Short s)))
          od ++
          do
              (path,s) <- destLongidT tk ;
              ifM (isConstructor (explode s))
                  (return (Con (SOME (Long_Short path s)) []))
                  (return (Var (Long_Short path s)))
          od ++
          (if tk = StarT then
             ifM (isSymbolicConstructor "*")
                 (return (Con (SOME (Short «*»)) []))
                 (return (Var (Short «*»)))
           else if tk = EqualsT then return (Var (Short «=»))
           else NONE)
        | _ => NONE
End -/
def ptree_OpID : mlptree → Option exp
  | .Nd (nt, _) [.Lf (.TOK tk, _)] =>
    if nt ≠ mkNT nOpID then none else
      let conOrVar := fun b name => ifM b (some (exp.Con (some name) [])) (some (.Ident name))
      (do
        let s ← destAlphaT tk
        conOrVar (isConstructor (explode s)) (.Short s)) <|>
      (do
        let s ← destSymbolT tk
        conOrVar (isSymbolicConstructor (explode s)) (.Short s)) <|>
      (do
        let (p, s) ← destLongidT tk
        conOrVar (isConstructor (explode s)) (Long_Short p s)) <|>
      (if tk = .StarT then
        conOrVar (isSymbolicConstructor (explode (ofString "*"))) (.Short (ofString "*"))
      else if tk = .EqualsT then some (.Ident (.Short (ofString "="))) else none)
  | _ => none

/- HOL4: Definition Papply_def:
  Papply pat arg =
    case pat of
      Pcon cn args => Pcon cn (args ++ [arg])
    | _ => pat
End -/
def Papply (p arg : pat) : pat :=
  match p with
  | .Pcon cn args => .Pcon cn (args ++ [arg])
  | _ => p

/- HOL4:   maybe_handleRef (Pcon (SOME (Short «Ref»)) [pat]) = Pref pat ∧
  maybe_handleRef p = p -/
def maybe_handleRef (p : pat) : pat :=
  match p with
  | .Pcon (some (.Short n)) [arg] => if n = ofString "Ref" then .Pref arg else p
  | _ => p

private def shortName (s : String) : id modN varN := .Short (ofString s)

/- HOL4: Definition ptree_Pattern_def[nocompute]:
  (ptree_Pattern nt (Lf _) = NONE) ∧
  (ptree_Pattern nt (Nd nm args) =
    if mkNT nt <> FST nm then NONE
    else if FST nm = mkNT nPbase then
      case args of
          [vic] =>
          ptree_Pattern nPtuple vic ++
          do
             cname <- ptree_ConstructorName vic;
             SOME(Pcon (SOME cname) [])
          od ++
          do vname <- ptree_V vic; SOME(Pvar vname) od ++
          do
            lf <- destLf vic;
            t <- destTOK lf;
            (do i <- destIntT t ; return (Plit (IntLit i)) od ++
             do s <- destStringT t ; return (Plit (StrLit s)) od ++
             do c <- destCharT t ; return (Plit (Char c)) od)
          od ++
          do assert(tokcheck vic UnderbarT) ; return Pany od
        | [lb; rb] =>
          if tokcheckl args [LbrackT; RbrackT] then
            SOME(Pcon (SOME (Short «[]»)) [])
          else if tokcheckl [lb] [OpT] then
            do e <- ptree_OpID rb ; EtoPat e od
          else NONE
        | [lb; plistpt; rb] =>
          do
            assert (tokcheckl [lb;rb] [LbrackT; RbrackT]);
            plist <- ptree_Plist plistpt;
            SOME (FOLDR (λp a. Pcon (SOME (Short «::»)) [p; a])
                        (Pcon (SOME (Short «[]»)) [])
                        plist)
          od
        | _ => NONE
    else if FST nm = mkNT nPConApp then
      case args of
        [cn] =>
        do
          cname <- ptree_ConstructorName cn ;
          return (Pcon (SOME cname) [])
        od
      | [capp_pt; base_pt] =>
        do
          capp <- ptree_Pattern nPConApp capp_pt ;
          base <- ptree_Pattern nPbase base_pt ;
          return (Papply capp base)
        od
      | _ => fail
    else if FST nm = mkNT nPapp then
      case args of
          [pb] => ptree_Pattern nPbase pb
        | [capp_pt; ppt] =>
          do
            capp <- ptree_Pattern nPConApp capp_pt;
            b <- ptree_Pattern nPbase ppt;
            return (maybe_handleRef (Papply capp b))
          od
        | _ => NONE
    else if FST nm = mkNT nPcons then
      case args of
          [papt] => ptree_Pattern nPapp papt
        | [papt; cons_t; pcons_pt] =>
          do
            assert (tokcheck cons_t (SymbolT «::»));
            pa <- ptree_Pattern nPapp papt;
            patt <- ptree_Pattern nPcons pcons_pt;
            SOME(Pcon (SOME (Short «::»)) [pa; patt])
          od
        | _ => NONE
    else if FST nm = mkNT nPas then
      case args of
          [papt] => ptree_Pattern nPcons papt
        | [vt; as_t; papt] =>
          do
            assert (tokcheck as_t AsT);
            pa <- ptree_Pattern nPcons papt;
            vtt <- ptree_V vt;
            SOME(Pas pa vtt)
          od
        | _ => fail
    else if FST nm = mkNT nPattern then
      case args of
          [pas] => ptree_Pattern nPas pas
        | [pas_pt; colon_t; type_pt] =>
          do
            assert (tokcheck colon_t ColonT);
            pc <- ptree_Pattern nPas pas_pt;
            ty <- ptree_Type nType type_pt;
            return (Ptannot pc ty)
          od
        | _ => fail
    else if FST nm = mkNT nPtuple then
      case args of
          [lp; rp] => do assert (tokcheckl [lp;rp] [LparT; RparT]);
                         return (Pcon NONE [])
                      od
        | [lp; pl_pt; rp] =>
          do
            assert (tokcheckl [lp;rp] [LparT; RparT]);
            pl <- ptree_Plist pl_pt;
            case pl of
                [] => NONE
              | [p] => SOME p
              | _ => SOME (Pcon NONE pl)
          od
        | _ => NONE
    else NONE) ∧

  (ptree_Plist (Lf _) = NONE) ∧
  (ptree_Plist (Nd nm args) =
     if FST nm <> mkNT nPatternList then NONE
     else
       case args of
           [p_pt] =>
           do
             p <- ptree_Pattern nPattern p_pt;
             SOME [p]
           od
         | [p; ct; pl] =>
           do
             assert (tokcheck ct CommaT);
             hdpat <- ptree_Pattern nPattern p;
             tlpats <- ptree_Plist pl;
             SOME(hdpat::tlpats)
           od
         | _ => NONE)
End -/
mutual
  noncomputable def ptree_Pattern (nt : MMLnonT) (p : mlptree) : Option pat :=
    match p with
    | .Lf _ => none
    | .Nd (n, _) args =>
      if n ≠ mkNT nt then none else
        match nt, args with
        | .nPbase, [x] =>
          ptree_Pattern .nPtuple x <|>
          (ptree_ConstructorName x).map (fun name => .Pcon (some name) []) <|>
          (ptree_V x).map pat.Pvar <|>
          (do
            let t ← leafToken x
            (destIntT t).map (pat.Plit ∘ lit.IntLit) <|>
            (destStringT t).map (pat.Plit ∘ lit.StrLit) <|>
            (destCharT t).map (pat.Plit ∘ lit.Char)) <|>
          (if tokcheck x .UnderbarT then some .Pany else none)
        | .nPbase, [lb, rb] =>
          if tokcheckl [lb, rb] [.LbrackT, .RbrackT] then some (.Pcon (some (shortName "[]")) [])
          else if tokcheck lb .OpT then (ptree_OpID rb).bind EtoPat else none
        | .nPbase, [lb, ps, rb] => do
          checked (tokcheckl [lb, rb] [.LbrackT, .RbrackT])
          let ps ← ptree_Plist ps
          some (ps.foldr (fun x acc => .Pcon (some (shortName "::")) [x, acc])
            (.Pcon (some (shortName "[]")) []))
        | .nPConApp, [c] => (ptree_ConstructorName c).map (fun name => .Pcon (some name) [])
        | .nPConApp, [c, b] => do
          let f ← ptree_Pattern .nPConApp c
          let a ← ptree_Pattern .nPbase b
          some (Papply f a)
        | .nPapp, [x] => ptree_Pattern .nPbase x
        | .nPapp, [c, b] => do
          let f ← ptree_Pattern .nPConApp c
          let a ← ptree_Pattern .nPbase b
          some (maybe_handleRef (Papply f a))
        | .nPcons, [x] => ptree_Pattern .nPapp x
        | .nPcons, [l, sep, r] => do
          checked (tokcheck sep (.SymbolT (ofString "::")))
          let a ← ptree_Pattern .nPapp l
          let b ← ptree_Pattern .nPcons r
          some (.Pcon (some (shortName "::")) [a, b])
        | .nPas, [x] => ptree_Pattern .nPcons x
        | .nPas, [name, kw, x] => do
          checked (tokcheck kw .AsT)
          let a ← ptree_Pattern .nPcons x
          let v ← ptree_V name
          some (.Pas a v)
        | .nPattern, [x] => ptree_Pattern .nPas x
        | .nPattern, [x, colon, ty] => do
          checked (tokcheck colon .ColonT)
          let a ← ptree_Pattern .nPas x
          let t ← ptree_Type .nType ty
          some (.Ptannot a t)
        | .nPtuple, [lp, rp] => do
          checked (tokcheckl [lp, rp] [.LparT, .RparT])
          some (.Pcon none [])
        | .nPtuple, [lp, ps, rp] => do
          checked (tokcheckl [lp, rp] [.LparT, .RparT])
          match ← ptree_Plist ps with
          | [] => none
          | [a] => some a
          | xs => some (.Pcon none xs)
        | _, _ => none
  termination_by sizeOf p

  noncomputable def ptree_Plist (p : mlptree) : Option (List pat) :=
    match p with
    | .Nd (nt, _) [a] => do
      checked (nt = mkNT nPatternList)
      let a ← ptree_Pattern .nPattern a
      some [a]
    | .Nd (nt, _) [a, sep, rest] => do
      checked (nt = mkNT nPatternList ∧ tokcheck sep .CommaT)
      let a ← ptree_Pattern .nPattern a
      let rest ← ptree_Plist rest
      some (a :: rest)
    | _ => none
  termination_by sizeOf p
end

/- HOL4: Definition ptree_PbaseList1_def:
  (ptree_PbaseList1 (Lf _) = NONE) ∧
  (ptree_PbaseList1 (Nd nm args) =
     if FST nm <> mkNT nPbaseList1 then NONE
     else
       case args of
           [p_pt] => lift SINGL (ptree_Pattern nPbase p_pt)
         | [p_pt; pl_pt] =>
               lift2 CONS
                     (ptree_Pattern nPbase p_pt)
                     (ptree_PbaseList1 pl_pt)
         | _ => NONE)
End -/
noncomputable def ptree_PbaseList1 (p : mlptree) : Option (List pat) :=
  match p with
  | .Nd (nt, _) [a] => do
    checked (nt = mkNT nPbaseList1)
    let a ← ptree_Pattern .nPbase a
    some [a]
  | .Nd (nt, _) [a, rest] => do
    checked (nt = mkNT nPbaseList1)
    let a ← ptree_Pattern .nPbase a
    let rest ← ptree_PbaseList1 rest
    some (a :: rest)
  | _ => none
termination_by sizeOf p

/- HOL4: Definition Eseq_encode_def:
  (Eseq_encode [] = NONE) ∧
  (Eseq_encode [e] = SOME e) ∧
  (Eseq_encode (e::es) =
   do
     body <- Eseq_encode es;
     SOME(Let NONE e body)
   od)
End -/
def Eseq_encode : List exp → Option exp
  | [] => none
  | [a] => some a
  | a :: rest => (Eseq_encode rest).map (exp.Let none a)

/- HOL4: Definition dest_Conk_def:
  (dest_Conk (Con x y) k v = k x y) /\
  (dest_Conk _ k v = v)
End -/
def dest_Conk (a : exp) (k : Option (id modN conN) → List exp → α) (fallback : α) : α :=
  match a with
  | .Con name args => k name args
  | _ => fallback

/- HOL4: Definition destFFIop_def[simp]:
  (destFFIop (FFI s) = SOME s) ∧
  (destFFIop _ = NONE)
End -/
def destFFIop : ast.op → Option mlstring.mlstring
  | .FFI s => some s
  | _ => none

/- HOL4: Definition strip_loc_expr_def:
 (strip_loc_expr (Lannot e l) =
    case (strip_loc_expr e) of
      (e0, _) => (e0, SOME l)) ∧
 (strip_loc_expr e = (e, NONE))
End -/
def strip_loc_expr : exp → exp × Option ast.locs
  | .Lannot a loc => ((strip_loc_expr a).1, some loc)
  | a => (a, none)

/- HOL4: Definition merge_locsopt_def:
  merge_locsopt (SOME (Locs l1 _)) (SOME (Locs _ l2)) = SOME (Locs l1 l2) ∧
  merge_locsopt _ _ = NONE
End -/
def merge_locsopt : Option ast.locs → Option ast.locs → Option ast.locs
  | some (.Locs l _), some (.Locs _ r) => some (.Locs l r)
  | _, _ => none

/- HOL4: Definition optLannot_def:
  optLannot NONE e = e ∧
  optLannot (SOME l) e = Lannot e l
End -/
def optLannot : Option ast.locs → exp → exp
  | none, e => e
  | some loc, e => .Lannot e loc

/- HOL4: Definition mkAst_App_def:
  mkAst_App a1 a2 =
    let (a10, loc1) = strip_loc_expr a1
    in
      dest_Conk a10
        (λnm_opt args.
          if nm_opt = SOME (Short «Ref») ∧ NULL args then App Opref [a2]
          else
            let (a2', loc2) = strip_loc_expr a2
            in
              optLannot (merge_locsopt loc1 loc2) (Con nm_opt (args ++ [a2'])))
        (case a10 of
           App opn args =>
             (case (destFFIop opn) of
                NONE => App Opapp [a1;a2]
              | SOME s => App opn (args ++ [a2]))
         | _ => App Opapp [a1;a2])
End -/
def mkAst_App (f a : exp) : exp :=
  let (bare, loc) := strip_loc_expr f
  dest_Conk bare (fun name args =>
    if name = some (shortName "Ref") ∧ args.isEmpty then .App .Opref [a]
    else
      let (arg, argLoc) := strip_loc_expr a
      optLannot (merge_locsopt loc argLoc) (.Con name (args ++ [arg])))
    (match bare with
    | .App op args =>
      match destFFIop op with
      | none => .App .Opapp [f, a]
      | some _ => .App op (args ++ [a])
    | _ => .App .Opapp [f, a])

/- HOL4: Definition dePat_def:
  (dePat (Pvar v) b = (v, b)) ∧
  (dePat p b = («», Mat (Var (Short «»)) [(p, b)]))
End -/
def dePat (p : pat) (body : exp) : varN × exp :=
  match p with
  | .Pvar name => (name, body)
  | _ => (ofString "", .Mat (.Ident (shortName "")) [(p, body)])

/- HOL4: Definition mkFun_def:
  mkFun p b = UNCURRY Fun (dePat p b)
End -/
def mkFun (p : pat) (e : exp) : exp := let (name, body) := dePat p e; .Fun name body

/- HOL4: Definition ptree_Eliteral_def:
  ptree_Eliteral (Lf _) = NONE ∧
  ptree_Eliteral (Nd nt subs) =
    do
      assert (LENGTH subs = 1 ∧ FST nt = mkNT nEliteral);
      lf <- destLf (HD subs);
      t <- destTOK lf;
      (do i <- destIntT t ; return (Lit (IntLit i)) od ++
       do c <- destCharT t ; return (Lit (Char c)) od ++
       do s <- destStringT t ; return (Lit (StrLit s)) od ++
       do n <- destWordT t ; return (Lit (Word64 (n2w n))) od ++
       do s <- destFFIT t ; return (App (FFI s) []) od)
    od
End -/
def ptree_Eliteral : mlptree → Option exp
  | .Nd (nt, _) [p] => do
    if nt ≠ mkNT nEliteral then none else
      let tk ← leafToken p
      (destIntT tk).map (exp.Lit ∘ lit.IntLit) <|>
      (destCharT tk).map (exp.Lit ∘ lit.Char) <|>
      (destStringT tk).map (exp.Lit ∘ lit.StrLit) <|>
      (destWordT tk).map (exp.Lit ∘ lit.Word64 ∘ BitVec.ofNat 64) <|>
      (destFFIT tk).map (fun s => .App (.FFI s) [])
  | _ => none

/- HOL4: Definition bind_loc_def:
  bind_loc (Lannot e l) l' = Lannot e l /\
  bind_loc e l = Lannot e l
End -/
def bind_loc (e : exp) (loc : ast.locs) : exp :=
  match e with
  | .Lannot _ _ => e
  | _ => .Lannot e loc

/- HOL4: Definition letFromPat_def:
  letFromPat p rhs body =
    case p of
      Pany => Let NONE rhs body
    | Pvar v => Let (SOME v) rhs body
    | _ => Mat rhs [(p,body)]
End -/
def letFromPat (p : pat) (rhs body : exp) : exp :=
  match p with
  | .Pany => .Let none rhs body
  | .Pvar v => .Let (some v) rhs body
  | _ => .Mat rhs [(p, body)]

/- HOL4: Definition ptree_StructName_def:
  ptree_StructName (Lf _) = NONE ∧
  ptree_StructName (Nd nm args) =
    if FST nm <> mkNT nStructName then NONE
    else
      case args of
          [pt] => destAlphaT ' (destTOK ' (destLf pt))
        | _ => NONE
End -/
def ptree_StructName : mlptree → Option modN
  | .Nd (nt, _) [p] => if nt = mkNT nStructName then (leafToken p).bind destAlphaT else none
  | _ => none

/- HOL4: Definition path_to_mods_def:
  path_to_mods End = [] ∧
  path_to_mods (Mod mn path) = mn::path_to_mods path
End -/
def path_to_mods : tokens.path → List modN
  | .End => []
  | .Mod name rest => name :: path_to_mods rest

/- HOL4: Definition ptree_ModPath_def:
  ptree_ModPath (Lf _) = NONE ∧
  ptree_ModPath (Nd nm args) =
    if FST nm ≠ mkNT nModPath then NONE
    else
      case args of
        [pt] =>
          OPTION_MAP (λmn. [mn]) (ptree_StructName pt) ++
          do
            tk <- destTOK ' (destLf pt);
            (path,mn) <- destLongidT tk;
            return (path_to_mods path ++ [mn])
          od
      | _ => NONE
End -/
def ptree_ModPath : mlptree → Option (List modN)
  | .Nd (nt, _) [p] =>
    if nt ≠ mkNT nModPath then none else
      (ptree_StructName p).map (fun s => [s]) <|> (do
        let (path, name) ← (leafToken p).bind destLongidT
        some (path_to_mods path ++ [name]))
  | _ => none

/- HOL4: Datatype:
  let_dec = LetVal pat exp
          | LetFun ((varN # varN # exp) list)
          | LetOpen locs (modN list)
End -/
inductive let_dec where
  | LetVal : pat → exp → let_dec
  | LetFun : List (varN × varN × exp) → let_dec
  | LetOpen : ast.locs → List modN → let_dec
  deriving Inhabited

/- HOL4: Definition let_dec_exp_def:
  let_dec_exp (LetVal p rhs) body = letFromPat p rhs body ∧
  let_dec_exp (LetFun funs) body = Letrec funs body ∧
  let_dec_exp (LetOpen locs path) body = Lannot (Open path body) locs
End -/
def let_dec_exp (d : let_dec) (body : exp) : exp :=
  match d with
  | .LetVal p rhs => letFromPat p rhs body
  | .LetFun fs => .Letrec fs body
  | .LetOpen loc path => .Lannot (.Open path body) loc


/- HOL4: Definition ptree_Expr_def[nocompute]:
  ptree_Expr ent (Lf _) = NONE ∧
  ptree_Expr ent (Nd (nt,loc) subs) =
  do
  e <- (if mkNT ent = nt then
      if nt = mkNT nEbase then
        case subs of
            [lpart; pt; rpart] =>
              if tokcheck lpart LparT then
                do
                  assert (tokcheck rpart RparT);
                  eseq <- ptree_Eseq pt;
                  Eseq_encode eseq
                od
              else
                do
                  assert(tokcheckl [lpart;rpart][LbrackT; RbrackT]);
                  elist <- ptree_Exprlist nElist1 pt;
                  SOME(FOLDR (λe acc. Con (SOME (Short «::»)) [e; acc])
                             (Con (SOME (Short «[]»)) [])
                         elist)
                od
          | [single] =>
              ptree_Eliteral single ++
              do
                s <- ptree_FQV single;
                SOME (Var s)
              od ++
              do cname <- ptree_ConstructorName single;
                 SOME (Con (SOME cname) [])
              od ++
              ptree_Expr nEtuple single
          | [lp;rp] => if tokcheckl [lp;rp][LparT;RparT] then
                         SOME (Con NONE [])
                       else if tokcheckl [lp;rp] [LbrackT; RbrackT] then
                         SOME (Con (SOME (Short «[]»)) [])
                       else if tokcheck lp OpT then
                         ptree_OpID rp
                       else
                         NONE
          | [lett;letdecs_pt;intok;ept;endt] =>
            do
              assert(tokcheckl [lett; intok; endt] [LetT; InT; EndT]);
              letdecs <- ptree_LetDecs letdecs_pt;
              eseq <- ptree_Eseq ept;
              e <- Eseq_encode eseq;
              SOME (FOLDR let_dec_exp e letdecs)
            od
          | _ => NONE
      else if nt = mkNT nEapp then
        case subs of
            [t1; t2] => do
                          a1 <- ptree_Expr nEapp t1;
                          a2 <- ptree_Expr nEbase t2;
                          SOME(mkAst_App a1 a2)
                        od
          | [t] => ptree_Expr nEbase t
          | _ => NONE
      else if nt = mkNT nEtuple then
        case subs of
            [lpart; el2; rpart] =>
            do
              assert (tokcheckl [lpart; rpart] [LparT; RparT]);
              es <- ptree_Exprlist nElist2 el2;
              SOME(Con NONE es)
            od
          | _ => NONE
      else if nt = mkNT nEmult then
        case subs of
          [t1; opt; t2] => do (* s will be *, /, div, or mod *)
            a1 <- ptree_Expr nEmult t1;
            a_op <- ptree_Op opt;
            a2 <- ptree_Expr nEapp t2;
            return(mk_binop a_op a1 a2)
          od
        | [t] => ptree_Expr nEapp t
        | _ => NONE
      else if nt = mkNT nEadd then
        case subs of
            [t1;opt;t2] => do
              a1 <- ptree_Expr nEadd t1;
              a_op <- ptree_Op opt;
              a2 <- ptree_Expr nEmult t2;
              return (mk_binop a_op a1 a2)
            od
          | [t] => ptree_Expr nEmult t
          | _ => NONE
      else if nt = mkNT nElistop then
        case subs of
            [t1;opt;t2] => do
              a1 <- ptree_Expr nEadd t1;
              a_op <- ptree_Op opt;
              a2 <- ptree_Expr nElistop t2;
              return (mk_binop a_op a1 a2)
            od
          | [t] => ptree_Expr nEadd t
          | _ => NONE
      else if nt = mkNT nErel then
        case subs of
            [t1;opt;t2] => do
              a1 <- ptree_Expr nErel t1;
              a_op <- ptree_Op opt;
              a2 <- ptree_Expr nElistop t2;
              return (mk_binop a_op a1 a2)
            od
          | [t] => ptree_Expr nElistop t
          | _ => NONE
      else if nt = mkNT nEcomp then
        case subs of
            [t1;opt;t2] => do
              a1 <- ptree_Expr nEcomp t1;
              a_op <- ptree_Op opt;
              a2 <- ptree_Expr nErel t2;
              return (mk_binop a_op a1 a2)
            od
          | [t] => ptree_Expr nErel t
          | _ => NONE
      else if nt = mkNT nEbefore then
        case subs of
          [t1;opt;t2] => do
            assert(tokcheck opt (AlphaT «before»));
            a1 <- ptree_Expr nEbefore t1;
            a2 <- ptree_Expr nEcomp t2;
            return (mk_binop (Short «before») a1 a2)
          od
        | [t] => ptree_Expr nEcomp t
        | _ => NONE
      else if nt = mkNT nEtyped then
        case subs of
          [e_pt; colon; ty_pt] => do
            assert(tokcheck colon ColonT);
            e <- ptree_Expr nEbefore e_pt;
            ty <- ptree_Type nType ty_pt;
            return (Tannot e ty)
          od
        | [t] => ptree_Expr nEbefore t
        | _ => NONE
      else if nt = mkNT nElogicAND then
        case subs of
            [t1;andt;t2] => do
              assert(tokcheck andt AndalsoT);
              a1 <- ptree_Expr nElogicAND t1;
              a2 <- ptree_Expr nEtyped t2;
              SOME(Log Andalso a1 a2)
            od
          | [t] => ptree_Expr nEtyped t
          | _ => NONE
      else if nt = mkNT nElogicOR then
        case subs of
            [t1;ort;t2] => do
              assert(tokcheck ort OrelseT);
              a1 <- ptree_Expr nElogicOR t1;
              a2 <- ptree_Expr nElogicAND t2;
              SOME (Log Orelse a1 a2)
            od
          | [t] => ptree_Expr nElogicAND t
          | _ => NONE
      else if nt = mkNT nEhandle then
        case subs of
            [pt] => ptree_Expr nElogicOR pt
          | [e1pt; handlet; ent] =>
            do
              assert(tokcheck handlet HandleT);
              e <- ptree_Expr nElogicOR e1pt;
              pes <- ptree_PEs ent;
              SOME(Handle e pes)
            od
          | _ => NONE
      else if nt = mkNT nE then
        case subs of
          | [t] => ptree_Expr nEhandle t
          | [raiset; ept] =>
            do
              assert(tokcheck raiset RaiseT);
              e <- ptree_Expr nE ept;
              SOME(Raise e)
            od
          | [fnt; pnt; arrowt; ent] =>
            do
              assert (tokcheckl [fnt; arrowt] [FnT; DarrowT]);
              p <- ptree_Pattern nPattern pnt;
              e <- ptree_Expr nE ent;
              SOME(mkFun p e)
            od ++ do
              assert (tokcheckl [fnt; arrowt] [CaseT; OfT]);
              e <- ptree_Expr nE pnt;
              pes <- ptree_PEs ent;
              SOME(Mat e pes)
            od
          | [ift;g;thent;te;elset;ee] => do
              assert(tokcheckl [ift;thent;elset] [IfT; ThenT; ElseT]);
              a1 <- ptree_Expr nE g;
              a2 <- ptree_Expr nE te;
              a3 <- ptree_Expr nE ee;
              SOME(If a1 a2 a3)
            od
          | _ => NONE
      else NONE
    else NONE);
    SOME(bind_loc e (to_locs loc))
  od  ∧
  (ptree_Exprlist nm ast =
     case ast of
         Lf _ => NONE
       | Nd (nt,_) subs =>
         if nt = mkNT nElist1 then
           case subs of
               [sing] => do e <- ptree_Expr nE sing; SOME [e] od
             | [e;ct;el1] =>
               do
                 assert(tokcheck ct CommaT);
                 front <- ptree_Expr nE e;
                 back <- ptree_Exprlist nElist1 el1 ;
                 SOME(front::back)
               od
             | _ => NONE
         else if nt = mkNT nElist2 then
           case subs of
               [e;ct;el1] =>
               do
                 assert(tokcheck ct CommaT);
                 front <- ptree_Expr nE e;
                 back <- ptree_Exprlist nElist1 el1 ;
                 SOME(front::back)
               od
             | _ => NONE
         else NONE) ∧
  ptree_AndFDecls ast =
    (case ast of
        Lf _ => NONE
      | Nd (nt,_) subs =>
        if nt = mkNT nAndFDecls then
          case subs of
              [single] => do fdec <- ptree_FDecl single; SOME ([fdec]) od
            | [fdecspt;andt;fdecpt] =>
              do
                assert(tokcheck andt AndT);
                fdecs <- ptree_AndFDecls fdecspt;
                fdec <- ptree_FDecl fdecpt;
                SOME(fdecs ++ [fdec])
              od
            | _ => NONE
        else NONE) ∧
  (ptree_FDecl ast =
    case ast of
        Lf _ => NONE
      | Nd (nt,_) subs =>
        if nt = mkNT nFDecl then
          case subs of
              [fname_pt; pats_pt; eqt; body_pt] =>
              do
                assert(tokcheck eqt EqualsT);
                fname <- ptree_V fname_pt;
                ps <- ptree_PbaseList1 pats_pt;
                p1 <- oHD ps;
                body0 <- ptree_Expr nE body_pt;
                SOME(fname,dePat p1 (FOLDR mkFun body0 (TL ps)))
              od
          | [fname_pt; pats_pt; colont; typept; eqt; body_pt] =>
              do
                assert(tokcheckl [colont; eqt] [ColonT; EqualsT]);
                fname <- ptree_V fname_pt;
                ps <- ptree_PbaseList1 pats_pt;
                p1 <- oHD ps;
                body0 <- ptree_Expr nE body_pt;
                ty <- ptree_Type nType typept;
                SOME(fname,dePat p1 (FOLDR mkFun (Tannot body0 ty) (TL ps)))
              od
          | _ => NONE
        else NONE) ∧
  (ptree_LetDecs ptree =
    case ptree of
        Lf _ => NONE
      | Nd (nt,_) args =>
        if nt <> mkNT nLetDecs then NONE
        else
          case args of
              [] => SOME []
            | [ld_pt; lds_pt] =>
              if tokcheck ld_pt SemicolonT then ptree_LetDecs lds_pt
              else
                do
                  ld <- ptree_LetDec ld_pt;
                  lds <- ptree_LetDecs lds_pt;
                  SOME (ld::lds)
                od
            | _ => NONE) ∧
  (ptree_LetDec ptree =
    case ptree of
        Lf _ => NONE
      | Nd (nt,locs) args =>
        if nt <> mkNT nLetDec then NONE
        else
          case args of
              [funtok; andfdecls_pt] =>
              do
                assert (tokcheck funtok FunT);
                fds <- ptree_AndFDecls andfdecls_pt;
                SOME (LetFun fds)
              od ++
              do
                assert (tokcheck funtok OpenT);
                path <- ptree_ModPath andfdecls_pt;
                SOME (LetOpen (to_locs locs) path)
              od
            | [valtok; p_pt; eqtok; e_pt] =>
              do
                assert(tokcheckl [valtok;eqtok] [ValT; EqualsT]);
                p <- ptree_Pattern nPattern p_pt;
                e <- ptree_Expr nE e_pt;
                SOME (LetVal p e)
              od
            | _ => NONE) ∧
  (ptree_PEs (Lf _) = NONE : (pat # exp) list option) ∧
  (ptree_PEs (Nd (nt,_) args) =
    if nt <> mkNT nPEs then NONE
    else
      case args of
          [pattern_pt; arrow_pt; pe_pt] =>
          do
            assert(tokcheck arrow_pt DarrowT);
            pat <- ptree_Pattern nPattern pattern_pt;
            (e, pes) <- ptree_PE pe_pt ;
            SOME((pat,e)::pes)
          od
        | _ => NONE) ∧
  (ptree_PE (Lf _) = NONE) ∧
  (ptree_PE (Nd (nt,_) args) =
     if nt <> mkNT nPE then NONE
     else
       case args of
           [eorraise_pt; pesfx_pt] =>
           do
             assert (tokcheck eorraise_pt RaiseT);
             (e, pes) <- ptree_PE pesfx_pt;
             SOME (Raise e, pes)
           od ++
           do
             e <- ptree_Expr nElogicOR eorraise_pt;
             (handlep, pes) <- ptree_PEsfx pesfx_pt;
             SOME (if handlep then (Handle e pes, [])
                   else (e, pes))
           od
         | [fncase_tok; epat_pt; arrowof_tok; last_pt] =>
           do
             assert (tokcheckl [fncase_tok; arrowof_tok] [FnT; DarrowT]);
             pat <- ptree_Pattern nPattern epat_pt;
             e <- ptree_Expr nE last_pt;
             SOME (mkFun pat e, [])
           od ++
           do
             assert (tokcheckl [fncase_tok; arrowof_tok] [CaseT; OfT]);
             e <- ptree_Expr nE epat_pt;
             pes <- ptree_PEs last_pt;
             SOME (Mat e pes, [])
           od
         | [iftok; ge_pt; thentok; then_pt; elsetok; else_pt] =>
           do
             assert (tokcheckl [iftok; thentok; elsetok] [IfT; ThenT; ElseT]);
             ge <- ptree_Expr nE ge_pt;
             te <- ptree_Expr nE then_pt;
             (ee,rest) <- ptree_PE else_pt;
             SOME (If ge te ee, rest)
           od
         | _ => NONE) ∧
  (ptree_PEsfx (Lf _) : (bool # (pat # exp) list) option = NONE) ∧
  (ptree_PEsfx (Nd (nt,_) args) =
     if nt <> mkNT nPEsfx then NONE
     else
       case args of
           [] => SOME (F, [])
         | [handlebar_tok; pes_pt] =>
           do
             assert (tokcheck handlebar_tok HandleT);
             pes <- ptree_PEs pes_pt;
             SOME (T, pes)
           od ++
           do
             assert (tokcheck handlebar_tok BarT);
             pes <- ptree_PEs pes_pt;
             SOME (F, pes)
           od
         | _ => NONE) ∧
  (ptree_Eseq (Lf _) = NONE) ∧
  (ptree_Eseq (Nd (nt,_) args) =
    if nt <> mkNT nEseq then NONE
    else
      case args of
          [single] =>
          do
            e <- ptree_Expr nE single;
            SOME[e]
          od
        | [e_pt; semi; seq_pt] =>
          do
            assert(tokcheck semi SemicolonT);
            e <- ptree_Expr nE e_pt;
            seq <- ptree_Eseq seq_pt;
            SOME(e::seq)
          od
        | _ => NONE)
End -/
mutual
  noncomputable def ptree_Expr (nt : MMLnonT) (p : mlptree) : Option exp :=
    match p with
    | .Lf _ => none
    | .Nd (n, loc) args => do
      checked (mkNT nt = n)
      let a ← match nt, args with
        | .nEbase, [lp, x, rp] =>
          if tokcheck lp .LparT then do
            checked (tokcheck rp .RparT)
            (ptree_Eseq x).bind Eseq_encode
          else do
            checked (tokcheckl [lp, rp] [.LbrackT, .RbrackT])
            let xs ← ptree_Exprlist .nElist1 x
            some (xs.foldr (fun e rest => .Con (some (shortName "::")) [e, rest])
              (.Con (some (shortName "[]")) []))
        | .nEbase, [x] =>
          ptree_Eliteral x <|> (ptree_FQV x).map exp.Ident <|>
          (ptree_ConstructorName x).map (fun name => .Con (some name) []) <|>
          ptree_Expr .nEtuple x
        | .nEbase, [lp, rp] =>
          if tokcheckl [lp, rp] [.LparT, .RparT] then some (.Con none [])
          else if tokcheckl [lp, rp] [.LbrackT, .RbrackT] then
            some (.Con (some (shortName "[]")) [])
          else if tokcheck lp .OpT then ptree_OpID rp else none
        | .nEbase, [kw, ds, inTok, body, endTok] => do
          checked (tokcheckl [kw, inTok, endTok] [.LetT, .InT, .EndT])
          let ds ← ptree_LetDecs ds
          let body ← (ptree_Eseq body).bind Eseq_encode
          some (ds.foldr let_dec_exp body)
        | .nEapp, [f, a] => do
          let f ← ptree_Expr .nEapp f
          let a ← ptree_Expr .nEbase a
          some (mkAst_App f a)
        | .nEapp, [x] => ptree_Expr .nEbase x
        | .nEtuple, [lp, x, rp] => do
          checked (tokcheckl [lp, rp] [.LparT, .RparT])
          (ptree_Exprlist .nElist2 x).map (exp.Con none)
        | .nEmult, [l, o, r] => do
          let a ← ptree_Expr .nEmult l
          let name ← ptree_Op o
          let b ← ptree_Expr .nEapp r
          some (mk_binop name a b)
        | .nEmult, [x] => ptree_Expr .nEapp x
        | .nEadd, [l, o, r] => do
          let a ← ptree_Expr .nEadd l
          let name ← ptree_Op o
          let b ← ptree_Expr .nEmult r
          some (mk_binop name a b)
        | .nEadd, [x] => ptree_Expr .nEmult x
        | .nElistop, [l, o, r] => do
          let a ← ptree_Expr .nEadd l
          let name ← ptree_Op o
          let b ← ptree_Expr .nElistop r
          some (mk_binop name a b)
        | .nElistop, [x] => ptree_Expr .nEadd x
        | .nErel, [l, o, r] => do
          let a ← ptree_Expr .nErel l
          let name ← ptree_Op o
          let b ← ptree_Expr .nElistop r
          some (mk_binop name a b)
        | .nErel, [x] => ptree_Expr .nElistop x
        | .nEcomp, [l, o, r] => do
          let a ← ptree_Expr .nEcomp l
          let name ← ptree_Op o
          let b ← ptree_Expr .nErel r
          some (mk_binop name a b)
        | .nEcomp, [x] => ptree_Expr .nErel x
        | .nEbefore, [l, o, r] => do
          checked (tokcheck o (.AlphaT (ofString "before")))
          let a ← ptree_Expr .nEbefore l
          let b ← ptree_Expr .nEcomp r
          some (mk_binop (shortName "before") a b)
        | .nEbefore, [x] => ptree_Expr .nEcomp x
        | .nEtyped, [x, colon, t] => do
          checked (tokcheck colon .ColonT)
          let a ← ptree_Expr .nEbefore x
          let t ← ptree_Type .nType t
          some (.Tannot a t)
        | .nEtyped, [x] => ptree_Expr .nEbefore x
        | .nElogicAND, [l, o, r] => do
          checked (tokcheck o .AndalsoT)
          let a ← ptree_Expr .nElogicAND l
          let b ← ptree_Expr .nEtyped r
          some (.Log .Andalso a b)
        | .nElogicAND, [x] => ptree_Expr .nEtyped x
        | .nElogicOR, [l, o, r] => do
          checked (tokcheck o .OrelseT)
          let a ← ptree_Expr .nElogicOR l
          let b ← ptree_Expr .nElogicAND r
          some (.Log .Orelse a b)
        | .nElogicOR, [x] => ptree_Expr .nElogicAND x
        | .nEhandle, [x, o, branches] => do
          checked (tokcheck o .HandleT)
          let a ← ptree_Expr .nElogicOR x
          let bs ← ptree_PEs branches
          some (.Handle a bs)
        | .nEhandle, [x] => ptree_Expr .nElogicOR x
        | .nE, [x] => ptree_Expr .nEhandle x
        | .nE, [o, x] => do
          checked (tokcheck o .RaiseT)
          (ptree_Expr .nE x).map exp.Raise
        | .nE, [kw, x, sep, rest] =>
          (do
            checked (tokcheckl [kw, sep] [.FnT, .DarrowT])
            let p ← ptree_Pattern .nPattern x
            let body ← ptree_Expr .nE rest
            some (mkFun p body)) <|> (do
            checked (tokcheckl [kw, sep] [.CaseT, .OfT])
            let a ← ptree_Expr .nE x
            let bs ← ptree_PEs rest
            some (.Mat a bs))
        | .nE, [kw, g, th, yes, el, no] => do
          checked (tokcheckl [kw, th, el] [.IfT, .ThenT, .ElseT])
          let g ← ptree_Expr .nE g
          let yes ← ptree_Expr .nE yes
          let no ← ptree_Expr .nE no
          some (.If g yes no)
        | _, _ => none
      some (bind_loc a (to_locs loc))
  termination_by sizeOf p

  noncomputable def ptree_Exprlist (_ : MMLnonT) (p : mlptree) : Option (List exp) :=
    match p with
    | .Nd (.inl .nElist1, _) [x] => (ptree_Expr .nE x).map (fun a => [a])
    | .Nd (nt, _) [x, comma, rest] => do
      checked ((nt = mkNT nElist1 ∨ nt = mkNT nElist2) ∧ tokcheck comma .CommaT)
      let a ← ptree_Expr .nE x
      let bs ← ptree_Exprlist .nElist1 rest
      some (a :: bs)
    | _ => none
  termination_by sizeOf p

  noncomputable def ptree_AndFDecls (p : mlptree) : Option (List (varN × varN × exp)) :=
    match p with
    | .Nd (nt, _) [f] => do
      checked (nt = mkNT nAndFDecls)
      (ptree_FDecl f).map (fun a => [a])
    | .Nd (nt, _) [fs, andTok, f] => do
      checked (nt = mkNT nAndFDecls ∧ tokcheck andTok .AndT)
      let fs ← ptree_AndFDecls fs
      let f ← ptree_FDecl f
      some (fs ++ [f])
    | _ => none
  termination_by sizeOf p

  noncomputable def ptree_FDecl (p : mlptree) : Option (varN × varN × exp) :=
    match p with
    | .Nd (nt, _) [fn, args, eq, b] => do
      checked (nt = mkNT nFDecl ∧ tokcheck eq .EqualsT)
      let fn ← ptree_V fn
      let args ← ptree_PbaseList1 args
      let first ← args.head?
      let body ← ptree_Expr .nE b
      some (fn, dePat first (args.tail.foldr mkFun body))
    | .Nd (nt, _) [fn, args, colon, ty, eq, b] => do
      checked (nt = mkNT nFDecl ∧ tokcheckl [colon, eq] [.ColonT, .EqualsT])
      let fn ← ptree_V fn
      let args ← ptree_PbaseList1 args
      let first ← args.head?
      let body ← ptree_Expr .nE b
      let t ← ptree_Type .nType ty
      some (fn, dePat first (args.tail.foldr mkFun (.Tannot body t)))
    | _ => none
  termination_by sizeOf p

  noncomputable def ptree_LetDecs (p : mlptree) : Option (List let_dec) :=
    match p with
    | .Nd (nt, _) [] => if nt = mkNT nLetDecs then some [] else none
    | .Nd (nt, _) [d, ds] => do
      checked (nt = mkNT nLetDecs)
      if tokcheck d .SemicolonT then ptree_LetDecs ds else
        let d ← ptree_LetDec d
        let ds ← ptree_LetDecs ds
        some (d :: ds)
    | _ => none
  termination_by sizeOf p

  noncomputable def ptree_LetDec (p : mlptree) : Option let_dec :=
    match p with
    | .Nd (nt, loc) [kw, ds] => do
      checked (nt = mkNT nLetDec)
      (do
        checked (tokcheck kw .FunT)
        (ptree_AndFDecls ds).map let_dec.LetFun) <|> (do
        checked (tokcheck kw .OpenT)
        (ptree_ModPath ds).map (let_dec.LetOpen (to_locs loc)))
    | .Nd (nt, _) [kw, a, eq, b] => do
      checked (nt = mkNT nLetDec ∧ tokcheckl [kw, eq] [.ValT, .EqualsT])
      let a ← ptree_Pattern .nPattern a
      let b ← ptree_Expr .nE b
      some (.LetVal a b)
    | _ => none
  termination_by sizeOf p

  noncomputable def ptree_PEs (p : mlptree) : Option (List (pat × exp)) :=
    match p with
    | .Nd (nt, _) [a, arrow, b] => do
      checked (nt = mkNT nPEs ∧ tokcheck arrow .DarrowT)
      let a ← ptree_Pattern .nPattern a
      let (b, rest) ← ptree_PE b
      some ((a, b) :: rest)
    | _ => none
  termination_by sizeOf p

  noncomputable def ptree_PE (p : mlptree) : Option (exp × List (pat × exp)) :=
    match p with
    | .Nd (nt, _) [x, y] => do
      checked (nt = mkNT nPE)
      (do
        checked (tokcheck x .RaiseT)
        let (e, ps) ← ptree_PE y
        some (.Raise e, ps)) <|> (do
        let e ← ptree_Expr .nElogicOR x
        let (isHandle, ps) ← ptree_PEsfx y
        some (if isHandle then (.Handle e ps, []) else (e, ps)))
    | .Nd (nt, _) [kw, x, sep, y] => do
      checked (nt = mkNT nPE)
      (do
        checked (tokcheckl [kw, sep] [.FnT, .DarrowT])
        let a ← ptree_Pattern .nPattern x
        let b ← ptree_Expr .nE y
        some (mkFun a b, [])) <|> (do
        checked (tokcheckl [kw, sep] [.CaseT, .OfT])
        let e ← ptree_Expr .nE x
        let ps ← ptree_PEs y
        some (.Mat e ps, []))
    | .Nd (nt, _) [kw, g, th, yes, el, no] => do
      checked (nt = mkNT nPE ∧ tokcheckl [kw, th, el] [.IfT, .ThenT, .ElseT])
      let g ← ptree_Expr .nE g
      let yes ← ptree_Expr .nE yes
      let (no, rest) ← ptree_PE no
      some (.If g yes no, rest)
    | _ => none
  termination_by sizeOf p

  noncomputable def ptree_PEsfx (p : mlptree) : Option (Bool × List (pat × exp)) :=
    match p with
    | .Nd (nt, _) [] => if nt = mkNT nPEsfx then some (false, []) else none
    | .Nd (nt, _) [kw, ps] => do
      checked (nt = mkNT nPEsfx ∧ (tokcheck kw .HandleT ∨ tokcheck kw .BarT))
      let branches ← ptree_PEs ps
      some (decide (tokcheck kw .HandleT), branches)
    | _ => none
  termination_by sizeOf p

  noncomputable def ptree_Eseq (p : mlptree) : Option (List exp) :=
    match p with
    | .Nd (nt, _) [x] => do
      checked (nt = mkNT nEseq)
      (ptree_Expr .nE x).map (fun a => [a])
    | .Nd (nt, _) [x, semi, rest] => do
      checked (nt = mkNT nEseq ∧ tokcheck semi .SemicolonT)
      let a ← ptree_Expr .nE x
      let bs ← ptree_Eseq rest
      some (a :: bs)
    | _ => none
  termination_by sizeOf p
end

/- HOL4: Definition ptree_OptTypEqn_def:
  ptree_OptTypEqn (Lf _) = NONE : ast_t option option ∧
  ptree_OptTypEqn (Nd nt args) =
    if FST nt <> mkNT nOptTypEqn then NONE
    else
      case args of
          [] => SOME NONE
        | [eqtok; typ_pt] =>
          do
            assert (tokcheck eqtok EqualsT);
            typ <- ptree_Type nType typ_pt;
            SOME (SOME typ)
          od
        | _ => NONE
End -/
noncomputable def ptree_OptTypEqn : mlptree → Option (Option ast_t)
  | .Nd (nt, _) [] => if nt = mkNT nOptTypEqn then some none else none
  | .Nd (nt, _) [eq, x] => do
    checked (nt = mkNT nOptTypEqn ∧ tokcheck eq .EqualsT)
    (ptree_Type .nType x).map some
  | _ => none

/- HOL4: Definition ptree_SpecLine_def:
  ptree_SpecLine (Lf _) = NONE ∧
  ptree_SpecLine (Nd nt args) =
    if FST nt <> mkNT nSpecLine then NONE
    else
      case args of
          [td_pt] =>
          do
            td <- ptree_TypeDec td_pt;
            SOME () (* (Stype td) *)
          od
        | [exntok; dcon_pt] =>
          do
            assert (tokcheck exntok ExceptionT);
            (nm,tys) <- ptree_Dconstructor dcon_pt;
            SOME() (* (Sexn nm tys) *)
          od
        | [typetok; tynm_pt; opteqn_pt] =>
          do
            assert(tokcheck typetok TypeT);
            (vs,nm) <- ptree_TypeName tynm_pt;
            opteqn <- ptree_OptTypEqn opteqn_pt;
            SOME() (* (case opteqn of
                     NONE => Stype_opq vs nm
                   | SOME ty => Stabbrev vs nm ty) *)
          od
        | [valtok; vname_pt; coltok; type_pt] =>
          do
            assert(tokcheckl [valtok;coltok] [ValT; ColonT]);
            vname <- ptree_V vname_pt;
            ty <- ptree_Type nType type_pt;
            SOME() (* (SDefinition vname ty)*)
          od
        | _ => NONE
End -/
noncomputable def ptree_SpecLine : mlptree → Option Unit
  | .Nd (nt, _) args => do
    checked (nt = mkNT nSpecLine)
    match args with
    | [d] => (ptree_TypeDec d).map (fun _ => ())
    | [kw, d] => do
      checked (tokcheck kw .ExceptionT)
      (ptree_Dconstructor d).map (fun _ => ())
    | [kw, n, eq] => do
      checked (tokcheck kw .TypeT)
      let _ ← ptree_TypeName n
      (ptree_OptTypEqn eq).map (fun _ => ())
    | [kw, n, colon, ty] => do
      checked (tokcheckl [kw, colon] [.ValT, .ColonT])
      let _ ← ptree_V n
      (ptree_Type .nType ty).map (fun _ => ())
    | _ => none
  | _ => none

/- HOL4: Definition ptree_SpeclineList_def:
  ptree_SpeclineList (Lf _) = NONE ∧
  ptree_SpeclineList (Nd nt args) =
    if FST nt <> mkNT nSpecLineList then NONE
    else
      case args of
          [] => SOME () (* [] *)
        | [sl_pt; sll_pt] =>
          if tokcheck sl_pt SemicolonT then ptree_SpeclineList sll_pt
          else
            do
              sl <- ptree_SpecLine sl_pt;
              sll <- ptree_SpeclineList sll_pt;
              SOME () (* (sl::sll) *)
            od
        | _ => NONE
End -/
noncomputable def ptree_SpeclineList (p : mlptree) : Option Unit :=
  match p with
  | .Nd (nt, _) [] => if nt = mkNT nSpecLineList then some () else none
  | .Nd (nt, _) [x, rest] => do
    checked (nt = mkNT nSpecLineList)
    if tokcheck x .SemicolonT then ptree_SpeclineList rest else
      let _ ← ptree_SpecLine x
      ptree_SpeclineList rest
  | _ => none
termination_by sizeOf p

/- HOL4: Definition ptree_SignatureValue_def:
  ptree_SignatureValue (Lf _) = NONE ∧
  ptree_SignatureValue (Nd nt args) =
    if FST nt <> mkNT nSignatureValue then NONE
    else
      case args of
          [sigtok; sll_pt; endtok] =>
          do
            assert(tokcheckl [sigtok; endtok] [SigT; EndT]);
            ptree_SpeclineList sll_pt
          od
        | _ => NONE
End -/
noncomputable def ptree_SignatureValue : mlptree → Option Unit
  | .Nd (nt, _) [kw, x, endTok] => do
    checked (nt = mkNT nSignatureValue ∧ tokcheckl [kw, endTok] [.SigT, .EndT])
    ptree_SpeclineList x
  | _ => none

private noncomputable def checkAscription : mlptree → Option (Option Unit)
  | .Nd (nt, _) [] => if nt = mkNT nOptionalSignatureAscription then some none else none
  | .Nd (nt, _) [sealTok, sig] => do
    checked (nt = mkNT nOptionalSignatureAscription ∧ tokcheck sealTok .SealT)
    (ptree_SignatureValue sig).map some
  | _ => none

/- HOL4: Definition ptree_Decl_def:
  (ptree_Decl pt : dec option =
    case pt of
       Lf _ => NONE
     | Nd (nt,locs) args =>
       if nt <> mkNT nDecl then NONE
       else
         case args of
             [dt] =>
             do
               tydec <- ptree_TypeDec dt;
               SOME (Dtype (to_locs locs) tydec)
             od ++ ptree_TypeAbbrevDec dt ++ ptree_Structure dt
           | [funtok; fdecls] =>
             do
               assert(tokcheck funtok FunT);
               fdecs <- ptree_AndFDecls fdecls;
               SOME (Dletrec (to_locs locs) fdecs)
             od ++
             do
               assert (tokcheck funtok ExceptionT);
               (enm, etys) <- ptree_Dconstructor fdecls;
               SOME (Dexn (to_locs locs) enm etys)
             od ++
             do
               assert (tokcheck funtok OpenT);
               path <- ptree_ModPath fdecls;
               SOME (Dopen (to_locs locs) path)
             od
           | [valtok; patpt; eqtok; ept] =>
             do
               assert (tokcheckl [valtok; eqtok] [ValT; EqualsT]);
               pat <- ptree_Pattern nPattern patpt;
               e <- ptree_Expr nE ept;
               SOME (Dlet (to_locs locs) pat e)
             od
           | [localtok; decls1_pt; intok; decls2_pt; endtok] =>
             do
               assert (tokcheckl [localtok; intok; endtok] [LocalT; InT; EndT]);
               decls1 <- ptree_Decls decls1_pt;
               decls2 <- ptree_Decls decls2_pt;
               return (Dlocal decls1 decls2)
             od
           | _ => NONE) /\
  ptree_Decls (Lf _) = NONE ∧
  (ptree_Decls (Nd (nt,_) args) =
    if nt <> mkNT nDecls then NONE
    else
      case args of
          [] => SOME []
        | [d_pt; ds_pt] =>
          if tokcheck d_pt SemicolonT then ptree_Decls ds_pt
          else
            do
              d <- ptree_Decl d_pt;
              ds <- ptree_Decls ds_pt;
              SOME(d::ds)
            od
        | _ => NONE) ∧
  ptree_Structure (Lf _) = NONE ∧
  ptree_Structure (Nd nt args) =
    if FST nt <> mkNT nStructure then NONE
    else
      case args of
          [structuretok; sname_pt; asc_opt; eqtok; structtok; ds_pt; endtok] =>
          do
            assert(tokcheckl [structtok; structuretok; eqtok;   endtok]
                             [StructT;   StructureT;   EqualsT; EndT]);
            sname <- ptree_StructName sname_pt;
            asc <- case asc_opt of
                       Lf _ => NONE
                     | Nd nt args =>
                         if FST nt <> mkNT nOptionalSignatureAscription then
                           NONE
                         else
                           case args of
                               [] => SOME NONE
                             | [sealtok; sig_pt] =>
                               do
                                 assert(tokcheck sealtok SealT);
                                 sigv <- ptree_SignatureValue sig_pt;
                                 SOME (SOME sigv)
                               od
                             | _ => NONE;
            ds <- ptree_Decls ds_pt;
            SOME(Dmod sname (*asc*) ds)
          od
        | _ => NONE
End -/
mutual
  noncomputable def ptree_Decl (p : mlptree) : Option dec :=
    match p with
    | .Lf _ => none
    | .Nd (nt, loc) args => do
      checked (nt = mkNT nDecl)
      match args with
      | [x] => (ptree_TypeDec x).map (dec.Dtype (to_locs loc)) <|>
        ptree_TypeAbbrevDec x <|> ptree_Structure x
      | [kw, x] =>
        (do
          checked (tokcheck kw .FunT)
          (ptree_AndFDecls x).map (dec.Dletrec (to_locs loc))) <|> (do
          checked (tokcheck kw .ExceptionT)
          let (name, tys) ← ptree_Dconstructor x
          some (.Dexn (to_locs loc) name tys)) <|> (do
          checked (tokcheck kw .OpenT)
          (ptree_ModPath x).map (dec.Dopen (to_locs loc)))
      | [kw, pat, eq, body] => do
        checked (tokcheckl [kw, eq] [.ValT, .EqualsT])
        let pat ← ptree_Pattern .nPattern pat
        let body ← ptree_Expr .nE body
        some (.Dlet (to_locs loc) pat body)
      | [kw, ds, inTok, rest, endTok] => do
        checked (tokcheckl [kw, inTok, endTok] [.LocalT, .InT, .EndT])
        let ds ← ptree_Decls ds
        let rest ← ptree_Decls rest
        some (.Dlocal ds rest)
      | _ => none
  termination_by sizeOf p

  noncomputable def ptree_Decls (p : mlptree) : Option (List dec) :=
    match p with
    | .Nd (nt, _) [] => if nt = mkNT nDecls then some [] else none
    | .Nd (nt, _) [x, rest] => do
      checked (nt = mkNT nDecls)
      if tokcheck x .SemicolonT then ptree_Decls rest else
        let x ← ptree_Decl x
        let rest ← ptree_Decls rest
        some (x :: rest)
    | _ => none
  termination_by sizeOf p

  noncomputable def ptree_Structure (p : mlptree) : Option dec :=
    match p with
    | .Nd (nt, _) [structureTok, name, asc, eq, structTok, ds, endTok] => do
      checked (nt = mkNT nStructure ∧
        tokcheckl [structTok, structureTok, eq, endTok] [.StructT, .StructureT, .EqualsT, .EndT])
      let name ← ptree_StructName name
      let _ ← checkAscription asc
      (ptree_Decls ds).map (dec.Dmod name)
    | _ => none
  termination_by sizeOf p
end

/- HOL4: Definition ptree_TopLevelDecs_def:
  ptree_TopLevelDecs (Lf _) = fail ∧
  (ptree_TopLevelDecs (Nd nt args) =
     if FST nt <> mkNT nTopLevelDecs then fail
     else
       case args of
           [] => return []
         | [td_pt; tds_pt] =>
           if tokcheck td_pt SemicolonT then ptree_TopLevelDecs tds_pt
           else
             do
               td <- ptree_Decl td_pt;
               tds <- ptree_NonETopLevelDecs tds_pt;
               return(td::tds)
             od
         | [e_pt; semitok; tds_pt] =>
           do
             assert (tokcheck semitok SemicolonT);
             e <- ptree_Expr nE e_pt;
             tds <- ptree_TopLevelDecs tds_pt;
             return (Dlet (to_locs (SND nt)) (Pvar «it») e :: tds)
           od
         | _ => NONE) ∧
  (ptree_NonETopLevelDecs (Lf _) = fail) ∧
  (ptree_NonETopLevelDecs (Nd nt args) =
     if FST nt <> mkNT nNonETopLevelDecs then fail
     else
       case args of
         [] => return []
       | [pt1 ; pt2] =>
         if tokcheck pt1 SemicolonT then ptree_TopLevelDecs pt2
         else
           do
             td <- ptree_Decl pt1 ;
             tds <- ptree_NonETopLevelDecs pt2 ;
             return (td :: tds)
           od
       | _ => fail)
End -/
mutual
  noncomputable def ptree_TopLevelDecs (p : mlptree) : Option (List dec) :=
    match p with
    | .Nd (nt, _) [] => if nt = mkNT nTopLevelDecs then some [] else none
    | .Nd (nt, _) [x, rest] => do
      checked (nt = mkNT nTopLevelDecs)
      if tokcheck x .SemicolonT then ptree_TopLevelDecs rest else
        let x ← ptree_Decl x
        let rest ← ptree_NonETopLevelDecs rest
        some (x :: rest)
    | .Nd (nt, loc) [x, semi, rest] => do
      checked (nt = mkNT nTopLevelDecs ∧ tokcheck semi .SemicolonT)
      let x ← ptree_Expr .nE x
      let rest ← ptree_TopLevelDecs rest
      some (.Dlet (to_locs loc) (.Pvar (ofString "it")) x :: rest)
    | _ => none
  termination_by sizeOf p

  noncomputable def ptree_NonETopLevelDecs (p : mlptree) : Option (List dec) :=
    match p with
    | .Nd (nt, _) [] => if nt = mkNT nNonETopLevelDecs then some [] else none
    | .Nd (nt, _) [x, rest] => do
      checked (nt = mkNT nNonETopLevelDecs)
      if tokcheck x .SemicolonT then ptree_TopLevelDecs rest else
        let x ← ptree_Decl x
        let rest ← ptree_NonETopLevelDecs rest
        some (x :: rest)
    | _ => none
  termination_by sizeOf p
end

/- HOL4: cmlPtreeConversion$recordtype.PCstate0.seldef.fixities_fupd updates fixities by applying a function to its current value. -/
def PCstate0.fixities_fupd (f : fmap mlstring.mlstring (Option Nat) → fmap mlstring.mlstring (Option Nat)) (s : PCstate0) : PCstate0 :=
  { s with fixities := f s.fixities }

/- HOL4: cmlPtreeConversion$recordtype.PCstate0.seldef.ctr_arities_fupd updates ctr_arities by applying a function to its current value. -/
def PCstate0.ctr_arities_fupd (f : fmap (id mlstring.mlstring mlstring.mlstring) Nat → fmap (id mlstring.mlstring mlstring.mlstring) Nat) (s : PCstate0) : PCstate0 :=
  { s with ctr_arities := f s.ctr_arities }

/- HOL4: let_dec_case_def
⊢ (∀a0 a1 f f0 f1. let_dec_CASE (LetVal a0 a1) f f0 f1 = f a0 a1) ∧
  (∀a0 f f0 f1. let_dec_CASE (LetFun a0) f f0 f1 = f0 a0) ∧
  ∀a0 a1 f f0 f1. let_dec_CASE (LetOpen a0 a1) f f0 f1 = f1 a0 a1 -/
abbrev let_dec_CASE {γ : Type w} := (@let_dec.casesOn (fun _ => γ))

/- HOL4: PCstate0_case_def
⊢ ∀a0 a1 f. PCstate0_CASE (PCstate0 a0 a1) f = f a0 a1 -/
abbrev PCstate0_CASE {γ : Type w} := (@PCstate0.casesOn (fun _ => γ))

/- HOL4: let_dec_size_def
⊢ (∀a0 a1. let_dec_size (LetVal a0 a1) = 1 + (pat_size a0 + exp_size a1)) ∧
  (∀a0. let_dec_size (LetFun a0) = 1 + list_size (pair_size mlstring_size (pair_size mlstring_size exp_size)) a0) ∧
  ∀a0 a1. let_dec_size (LetOpen a0 a1) = 1 + (locs_size a0 + list_size mlstring_size a1) -/
def let_dec_size : let_dec → Nat
  | .LetVal a0 a1 => 1 + (ast.pat_size a0 + ast.exp_size a1)
  | .LetFun a0 => 1 + list.list_size (pair.pair_size mlstring.mlstring_size (pair.pair_size mlstring.mlstring_size ast.exp_size)) a0
  | .LetOpen a0 a1 => 1 + (ast.locs_size a0 + list.list_size mlstring.mlstring_size a1)

/- HOL4: PCstate0_size_def
⊢ ∀a0 a1.
    PCstate0_size (PCstate0 a0 a1) =
    1 + (fmap_size (λk. 0) (λv. 1 + option_size (λx. x) v) a0 + fmap_size (λk. 0) ($+ 1) a1) -/
noncomputable def PCstate0_size : PCstate0 → Nat
  | .mk fixes arities =>
    1 + (fmap_size (fun _ => 0) (fun v => 1 + option.option_size (fun x => x) v) fixes +
      fmap_size (fun _ => 0) (fun x => 1 + x) arities)

section

set_option maxRecDepth 2048

/- HOL4: cmlPtreeConversion$let_dec_CONS takes the right-associated sum of constructor argument products. -/
abbrev let_decRep :=
  Sum (ast.pat × ast.exp) (Sum ((List (ast.varN × ast.varN × ast.exp))) (ast.locs × List ast.modN))

/- HOL4: cmlPtreeConversion$let_dec_CONS = let_dec_ABS. -/
def let_dec_CONS : let_decRep → cmlPtreeConversion.let_dec
  | .inl (x0, x1) => .LetVal x0 x1
  | .inr (.inl (x0)) => .LetFun x0
  | .inr (.inr ((x0, x1))) => .LetOpen x0 x1

/- HOL4: cmlPtreeConversion$let_dec_ABS is the abstraction in let_dec_ABSREP. -/
abbrev let_dec_ABS : let_decRep → cmlPtreeConversion.let_dec := let_dec_CONS

/- HOL4: cmlPtreeConversion$let_dec_REP is the representation in let_dec_ABSREP. -/
def let_dec_REP : cmlPtreeConversion.let_dec → let_decRep
  | .LetVal x0 x1 => .inl (x0, x1)
  | .LetFun x0 => .inr (.inl (x0))
  | .LetOpen x0 x1 => .inr (.inr ((x0, x1)))

/- HOL4: cmlPtreeConversion$PCstate0_CONS takes the right-associated sum of constructor argument products. -/
abbrev PCstate0Rep :=
  finite_map.fmap mlstring.mlstring (Option Nat) × finite_map.fmap («namespace».id mlstring.mlstring mlstring.mlstring) Nat

/- HOL4: cmlPtreeConversion$PCstate0_CONS = PCstate0_ABS. -/
def PCstate0_CONS : PCstate0Rep → cmlPtreeConversion.PCstate0
  | (x0, x1) => .mk x0 x1

/- HOL4: cmlPtreeConversion$PCstate0_ABS is the abstraction in PCstate0_ABSREP. -/
abbrev PCstate0_ABS : PCstate0Rep → cmlPtreeConversion.PCstate0 := PCstate0_CONS

/- HOL4: cmlPtreeConversion$PCstate0_REP is the representation in PCstate0_ABSREP. -/
def PCstate0_REP : cmlPtreeConversion.PCstate0 → PCstate0Rep
  | .mk x0 x1 => (x0, x1)

end

open Classical

/- HOL4:
  ∀ty.
    detuplify ty =
    pmatch ty of
      Attup args => args
    | ty => [ty]
-/
theorem detuplify_pmatch :
  ∀ (ty : ast_t), detuplify ty = (match ty with
    | ast.ast_t.Attup args => args
    | ty => [ty]) := by sorry

/- HOL4:
(ptree_Pattern nPattern (Lf l) = NONE ∧
   ptree_Pattern nPattern (Nd nm args) =
   if FST nm ≠ mkNT nPattern then NONE
   else
     case args of
       [] => NONE
     | [pas] => ptree_Pattern nPas pas
     | [pas; colon_t] => NONE
     | [pas; colon_t; type_pt] =>
       OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck colon_t ColonT))
         (OPTION_BIND (ptree_Pattern nPas pas) (λpc. OPTION_BIND (ptree_Type nType type_pt) (λty. SOME (Ptannot pc ty))))
     | pas::colon_t::type_pt::v14::v15 => NONE) ∧
  (ptree_Pattern nPapp (Lf l) = NONE ∧
   ptree_Pattern nPapp (Nd nm args) =
   if FST nm ≠ mkNT nPapp then NONE
   else
     case args of
       [] => NONE
     | [pb] => ptree_Pattern nPbase pb
     | [pb; ppt] =>
       OPTION_BIND (ptree_Pattern nPConApp pb)
         (λcapp. OPTION_BIND (ptree_Pattern nPbase ppt) (λb. SOME (maybe_handleRef (Papply capp b))))
     | pb::ppt::v10::v11 => NONE) ∧
  (ptree_Pattern nPcons (Lf l) = NONE ∧
   ptree_Pattern nPcons (Nd nm args) =
   if FST nm ≠ mkNT nPcons then NONE
   else
     case args of
       [] => NONE
     | [papt] => ptree_Pattern nPapp papt
     | [papt; cons_t] => NONE
     | [papt; cons_t; pcons_pt] =>
       OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck cons_t (SymbolT «::»)))
         (OPTION_BIND (ptree_Pattern nPapp papt)
            (λpa. OPTION_BIND (ptree_Pattern nPcons pcons_pt) (λpatt. SOME (Pcon (SOME (Short «::»)) [pa; patt]))))
     | papt::cons_t::pcons_pt::v14::v15 => NONE) ∧
  (ptree_Pattern nPas (Lf l) = NONE ∧
   ptree_Pattern nPas (Nd nm args) =
   if FST nm ≠ mkNT nPas then NONE
   else
     case args of
       [] => NONE
     | [papt] => ptree_Pattern nPcons papt
     | [papt; as_t] => NONE
     | [papt; as_t; papt'] =>
       OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck as_t AsT))
         (OPTION_BIND (ptree_Pattern nPcons papt') (λpa. OPTION_BIND (ptree_V papt) (λvtt. SOME (Pas pa vtt))))
     | papt::as_t::papt'::v14::v15 => NONE) ∧
  (ptree_Pattern nPbase (Lf l) = NONE ∧
   ptree_Pattern nPbase (Nd nm args) =
   if FST nm ≠ mkNT nPbase then NONE
   else
     case args of
       [] => NONE
     | [vic] =>
       OPTION_CHOICE
         (OPTION_CHOICE
            (OPTION_CHOICE
               (OPTION_CHOICE (ptree_Pattern nPtuple vic)
                  (OPTION_BIND (ptree_ConstructorName vic) (λcname. SOME (Pcon (SOME cname) []))))
               (OPTION_BIND (ptree_V vic) (λvname. SOME (Pvar vname))))
            (OPTION_BIND (destLf vic)
               (λlf.
                  OPTION_BIND (destTOK lf)
                    (λt.
                       OPTION_CHOICE
                         (OPTION_CHOICE (OPTION_BIND (destIntT t) (λi. SOME (Plit (IntLit i))))
                            (OPTION_BIND (destStringT t) (λs. SOME (Plit (StrLit s)))))
                         (OPTION_BIND (destCharT t) (λc. SOME (Plit (Char c))))))))
         (OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck vic UnderbarT)) (SOME Pany))
     | [vic; rb] =>
       if tokcheckl args [LbrackT; RbrackT] then SOME (Pcon (SOME (Short «[]»)) [])
       else if tokcheckl [vic] [OpT] then OPTION_BIND (ptree_OpID rb) (λe. EtoPat e)
       else NONE
     | [vic; rb; rb'] =>
       OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [vic; rb'] [LbrackT; RbrackT]))
         (OPTION_BIND (ptree_Plist rb)
            (λplist. SOME (FOLDR (λp a. Pcon (SOME (Short «::»)) [p; a]) (Pcon (SOME (Short «[]»)) []) plist)))
     | vic::rb::rb'::v14::v15 => NONE) ∧
  (ptree_Pattern nPConApp (Lf l) = NONE ∧
   ptree_Pattern nPConApp (Nd nm args) =
   if FST nm ≠ mkNT nPConApp then NONE
   else
     case args of
       [] => NONE
     | [cn] => OPTION_BIND (ptree_ConstructorName cn) (λcname. SOME (Pcon (SOME cname) []))
     | [cn; base_pt] =>
       OPTION_BIND (ptree_Pattern nPConApp cn)
         (λcapp. OPTION_BIND (ptree_Pattern nPbase base_pt) (λbase. SOME (Papply capp base)))
     | cn::base_pt::v10::v11 => NONE) ∧ ptree_Pattern nPtuple (Lf l) = NONE ∧
  ptree_Pattern nPtuple (Nd nm args) =
  if FST nm ≠ mkNT nPtuple then NONE
  else
    case args of
      [] => NONE
    | [lp] => NONE
    | [lp; rp] => OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [lp; rp] [LparT; RparT])) (SOME (Pcon NONE []))
    | [lp; rp; rp'] =>
      OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [lp; rp'] [LparT; RparT]))
        (OPTION_BIND (ptree_Plist rp) (λpl. case pl of [] => NONE | [p] => SOME p | p::v6::v7 => SOME (Pcon NONE pl)))
    | lp::rp::rp'::v17::v18 => NONE
-/
theorem ptree_Pattern_pevaled :
  (ptree_Pattern nPattern (grammar.parsetree.Lf l) = none ∧
  ptree_Pattern nPattern (grammar.parsetree.Nd nm args) = (if Prod.fst nm ≠ mkNT nPattern then
    none
  else
    (match args with
      | [] => none
      | [pas] => ptree_Pattern nPas pas
      | [pas, colon_t] => none
      | [pas, colon_t, type_pt] => 
        option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheck colon_t tokens.token.ColonT)) (Option.bind (ptree_Pattern nPas pas) (fun pc => Option.bind (ptree_Type nType type_pt) (fun ty => some (ast.pat.Ptannot pc ty))))
      | pas :: colon_t :: type_pt :: v14 :: v15 => none))) ∧
  (ptree_Pattern nPapp (grammar.parsetree.Lf l) = none ∧
  ptree_Pattern nPapp (grammar.parsetree.Nd nm args) = (if Prod.fst nm ≠ mkNT nPapp then
    none
  else
    (match args with
      | [] => none
      | [pb] => ptree_Pattern nPbase pb
      | [pb, ppt] => 
        Option.bind (ptree_Pattern nPConApp pb) (fun capp => Option.bind (ptree_Pattern nPbase ppt) (fun b => some (maybe_handleRef (Papply capp b))))
      | pb :: ppt :: v10 :: v11 => none))) ∧
  (ptree_Pattern nPcons (grammar.parsetree.Lf l) = none ∧
  ptree_Pattern nPcons (grammar.parsetree.Nd nm args) = (if Prod.fst nm ≠ mkNT nPcons then
    none
  else
    (match args with
      | [] => none
      | [papt] => ptree_Pattern nPapp papt
      | [papt, cons_t] => none
      | [papt, cons_t, pcons_pt] => 
        option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheck cons_t (tokens.token.SymbolT (mlstring.ofString "::")))) (Option.bind (ptree_Pattern nPapp papt) (fun pa => Option.bind (ptree_Pattern nPcons pcons_pt) (fun patt => some (ast.pat.Pcon (some («namespace».id.Short (mlstring.ofString "::"))) [pa, patt]))))
      | papt :: cons_t :: pcons_pt :: v14 :: v15 => none))) ∧
  (ptree_Pattern nPas (grammar.parsetree.Lf l) = none ∧
  ptree_Pattern nPas (grammar.parsetree.Nd nm args) = (if Prod.fst nm ≠ mkNT nPas then
    none
  else
    (match args with
      | [] => none
      | [papt] => ptree_Pattern nPcons papt
      | [papt, as_t] => none
      | [papt, as_t, papt'] => 
        option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheck as_t tokens.token.AsT)) (Option.bind (ptree_Pattern nPcons papt') (fun pa => Option.bind (ptree_V papt) (fun vtt => some (ast.pat.Pas pa vtt))))
      | papt :: as_t :: papt' :: v14 :: v15 => none))) ∧
  (ptree_Pattern nPbase (grammar.parsetree.Lf l) = none ∧
  ptree_Pattern nPbase (grammar.parsetree.Nd nm args) = (if Prod.fst nm ≠ mkNT nPbase then
    none
  else
    (match args with
      | [] => none
      | [vic] => 
        option.OPTION_CHOICE (option.OPTION_CHOICE (option.OPTION_CHOICE (option.OPTION_CHOICE (ptree_Pattern nPtuple vic) (Option.bind (ptree_ConstructorName vic) (fun cname => some (ast.pat.Pcon (some cname) [])))) (Option.bind (ptree_V vic) (fun vname => some (ast.pat.Pvar vname)))) (Option.bind (tokenUtils.destLf vic) (fun lf => Option.bind (tokenUtils.destTOK lf) (fun t => option.OPTION_CHOICE (option.OPTION_CHOICE (Option.bind (tokenUtils.destIntT t) (fun i => some (ast.pat.Plit (ast.lit.IntLit i)))) (Option.bind (tokenUtils.destStringT t) (fun s => some (ast.pat.Plit (ast.lit.StrLit s))))) (Option.bind (tokenUtils.destCharT t) (fun c => some (ast.pat.Plit (ast.lit.Char c)))))))) (option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheck vic tokens.token.UnderbarT)) (some ast.pat.Pany))
      | [vic, rb] => 
        (if tokcheckl args [tokens.token.LbrackT, tokens.token.RbrackT] then
          some (ast.pat.Pcon (some («namespace».id.Short (mlstring.ofString "[]"))) [])
        else
          if tokcheckl [vic] [tokens.token.OpT] then Option.bind (ptree_OpID rb) (fun e => EtoPat e) else none)
      | [vic, rb, rb'] => 
        option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheckl [vic, rb'] [tokens.token.LbrackT, tokens.token.RbrackT])) (Option.bind (ptree_Plist rb) (fun plist => some (List.foldr (fun p a => ast.pat.Pcon (some («namespace».id.Short (mlstring.ofString "::"))) [p, a]) (ast.pat.Pcon (some («namespace».id.Short (mlstring.ofString "[]"))) []) plist)))
      | vic :: rb :: rb' :: v14 :: v15 => none))) ∧
  (ptree_Pattern nPConApp (grammar.parsetree.Lf l) = none ∧
  ptree_Pattern nPConApp (grammar.parsetree.Nd nm args) = (if Prod.fst nm ≠ mkNT nPConApp then
    none
  else
    (match args with
      | [] => none
      | [cn] => Option.bind (ptree_ConstructorName cn) (fun cname => some (ast.pat.Pcon (some cname) []))
      | [cn, base_pt] => 
        Option.bind (ptree_Pattern nPConApp cn) (fun capp => Option.bind (ptree_Pattern nPbase base_pt) (fun base => some (Papply capp base)))
      | cn :: base_pt :: v10 :: v11 => none))) ∧
  ptree_Pattern nPtuple (grammar.parsetree.Lf l) = none ∧
  ptree_Pattern nPtuple (grammar.parsetree.Nd nm args) = (if Prod.fst nm ≠ mkNT nPtuple then
    none
  else
    (match args with
      | [] => none
      | [lp] => none
      | [lp, rp] => 
        option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheckl [lp, rp] [tokens.token.LparT, tokens.token.RparT])) (some (ast.pat.Pcon none []))
      | [lp, rp, rp'] => 
        option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheckl [lp, rp'] [tokens.token.LparT, tokens.token.RparT])) (Option.bind (ptree_Plist rp) (fun pl => (match pl with
          | [] => none
          | [p] => some p
          | p :: v6 :: v7 => some (ast.pat.Pcon none pl))))
      | lp :: rp :: rp' :: v17 :: v18 => none)) := by sorry

/- HOL4:
(∀nm args.
     ptree_Plist (Nd nm args) =
     if FST nm ≠ mkNT nPatternList then NONE
     else
       case args of
         [] => NONE
       | [p_pt] => OPTION_BIND (ptree_Pattern nPattern p_pt) (λp. SOME [p])
       | [p_pt; ct] => NONE
       | [p_pt; ct; pl] =>
         OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck ct CommaT))
           (OPTION_BIND (ptree_Pattern nPattern p_pt)
              (λhdpat. OPTION_BIND (ptree_Plist pl) (λtlpats. SOME (hdpat::tlpats))))
       | p_pt::ct::pl::v14::v15 => NONE) ∧ ∀v1. ptree_Plist (Lf v1) = NONE
-/
theorem ptree_Plist_thm :
  (∀ nm args, ptree_Plist (grammar.parsetree.Nd nm args) = (if Prod.fst nm ≠ mkNT nPatternList then
    none
  else
    (match args with
      | [] => none
      | [p_pt] => Option.bind (ptree_Pattern nPattern p_pt) (fun p => some [p])
      | [p_pt, ct] => none
      | [p_pt, ct, pl] => 
        option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheck ct tokens.token.CommaT)) (Option.bind (ptree_Pattern nPattern p_pt) (fun hdpat => Option.bind (ptree_Plist pl) (fun tlpats => some (hdpat :: tlpats))))
      | p_pt :: ct :: pl :: v14 :: v15 => none))) ∧
  (∀ v1, ptree_Plist (grammar.parsetree.Lf v1) = none) := by sorry

/- HOL4:
  COND (p = q) t e = COND (q = p) t e
-/
theorem dumb1 {p q : α} {t e : β} :
  (if p = q then t else e) = (if q = p then t else e) := by sorry

/- HOL4:
  COND gd t NONE = OPTION_IGNORE_BIND (assert gd) t
-/
theorem dumb2 {gd : Prop} {t : Option α} :
  (if gd then t else none) = option.OPTION_IGNORE_BIND (option.OPTION_GUARD gd) t := by sorry

/- HOL4:
(∀v0 ent. ptree_Expr ent (Lf v0) = NONE) ∧
  (∀subs nt loc ent.
     ptree_Expr ent (Nd (nt,loc) subs) =
     OPTION_BIND
       (if nt = mkNT ent then
          if nt = mkNT nEbase then
            (case subs of
               [] => NONE
             | [lpart] =>
               OPTION_CHOICE
                 (OPTION_CHOICE
                    (OPTION_CHOICE (ptree_Eliteral lpart) (OPTION_BIND (ptree_FQV lpart) (λs. SOME (Var s))))
                    (OPTION_BIND (ptree_ConstructorName lpart) (λcname. SOME (Con (SOME cname) []))))
                 (ptree_Expr nEtuple lpart)
             | [lpart; pt] =>
               if tokcheckl [lpart; pt] [LparT; RparT] then SOME (Con NONE [])
               else if tokcheckl [lpart; pt] [LbrackT; RbrackT] then SOME (Con (SOME (Short «[]»)) [])
               else if tokcheck lpart OpT then ptree_OpID pt
               else NONE
             | [lpart; pt; rpart] =>
               if tokcheck lpart LparT then
                 OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck rpart RparT))
                   (OPTION_BIND (ptree_Eseq pt) (λeseq. Eseq_encode eseq))
               else
                 OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [lpart; rpart] [LbrackT; RbrackT]))
                   (OPTION_BIND (ptree_Exprlist nElist1 pt)
                      (λelist.
                         SOME (FOLDR (λe acc. Con (SOME (Short «::»)) [e; acc]) (Con (SOME (Short «[]»)) []) elist)))
             | [lpart; pt; rpart; ept] => NONE
             | [lpart; pt; rpart; ept; endt] =>
               OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [lpart; rpart; endt] [LetT; InT; EndT]))
                 (OPTION_BIND (ptree_LetDecs pt)
                    (λletdecs.
                       OPTION_BIND (ptree_Eseq ept)
                         (λeseq. OPTION_BIND (Eseq_encode eseq) (λe. SOME (FOLDR let_dec_exp e letdecs)))))
             | lpart::pt::rpart::ept::endt::v22::v23 => NONE)
          else if nt = mkNT nEapp then
            (case subs of
               [] => NONE
             | [t1] => ptree_Expr nEbase t1
             | [t1; t2] =>
               OPTION_BIND (ptree_Expr nEapp t1) (λa1. OPTION_BIND (ptree_Expr nEbase t2) (λa2. SOME (mkAst_App a1 a2)))
             | t1::t2::v10::v11 => NONE)
          else if nt = mkNT nEtuple then
            (case subs of
               [] => NONE
             | [lpart] => NONE
             | [lpart; el2] => NONE
             | [lpart; el2; rpart] =>
               OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [lpart; rpart] [LparT; RparT]))
                 (OPTION_BIND (ptree_Exprlist nElist2 el2) (λes. SOME (Con NONE es)))
             | lpart::el2::rpart::v14::v15 => NONE)
          else if nt = mkNT nEmult then
            (case subs of
               [] => NONE
             | [t1] => ptree_Expr nEapp t1
             | [t1; opt] => NONE
             | [t1; opt; t2] =>
               OPTION_BIND (ptree_Expr nEmult t1)
                 (λa1.
                    OPTION_BIND (ptree_Op opt)
                      (λa_op. OPTION_BIND (ptree_Expr nEapp t2) (λa2. SOME (mk_binop a_op a1 a2))))
             | t1::opt::t2::v14::v15 => NONE)
          else if nt = mkNT nEadd then
            (case subs of
               [] => NONE
             | [t1] => ptree_Expr nEmult t1
             | [t1; opt] => NONE
             | [t1; opt; t2] =>
               OPTION_BIND (ptree_Expr nEadd t1)
                 (λa1.
                    OPTION_BIND (ptree_Op opt)
                      (λa_op. OPTION_BIND (ptree_Expr nEmult t2) (λa2. SOME (mk_binop a_op a1 a2))))
             | t1::opt::t2::v14::v15 => NONE)
          else if nt = mkNT nElistop then
            (case subs of
               [] => NONE
             | [t1] => ptree_Expr nEadd t1
             | [t1; opt] => NONE
             | [t1; opt; t2] =>
               OPTION_BIND (ptree_Expr nEadd t1)
                 (λa1.
                    OPTION_BIND (ptree_Op opt)
                      (λa_op. OPTION_BIND (ptree_Expr nElistop t2) (λa2. SOME (mk_binop a_op a1 a2))))
             | t1::opt::t2::v14::v15 => NONE)
          else if nt = mkNT nErel then
            (case subs of
               [] => NONE
             | [t1] => ptree_Expr nElistop t1
             | [t1; opt] => NONE
             | [t1; opt; t2] =>
               OPTION_BIND (ptree_Expr nErel t1)
                 (λa1.
                    OPTION_BIND (ptree_Op opt)
                      (λa_op. OPTION_BIND (ptree_Expr nElistop t2) (λa2. SOME (mk_binop a_op a1 a2))))
             | t1::opt::t2::v14::v15 => NONE)
          else if nt = mkNT nEcomp then
            (case subs of
               [] => NONE
             | [t1] => ptree_Expr nErel t1
             | [t1; opt] => NONE
             | [t1; opt; t2] =>
               OPTION_BIND (ptree_Expr nEcomp t1)
                 (λa1.
                    OPTION_BIND (ptree_Op opt)
                      (λa_op. OPTION_BIND (ptree_Expr nErel t2) (λa2. SOME (mk_binop a_op a1 a2))))
             | t1::opt::t2::v14::v15 => NONE)
          else if nt = mkNT nEbefore then
            (case subs of
               [] => NONE
             | [t1] => ptree_Expr nEcomp t1
             | [t1; opt] => NONE
             | [t1; opt; t2] =>
               OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck opt (AlphaT «before»)))
                 (OPTION_BIND (ptree_Expr nEbefore t1)
                    (λa1. OPTION_BIND (ptree_Expr nEcomp t2) (λa2. SOME (mk_binop (Short «before») a1 a2))))
             | t1::opt::t2::v14::v15 => NONE)
          else if nt = mkNT nEtyped then
            (case subs of
               [] => NONE
             | [e_pt] => ptree_Expr nEbefore e_pt
             | [e_pt; colon] => NONE
             | [e_pt; colon; ty_pt] =>
               OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck colon ColonT))
                 (OPTION_BIND (ptree_Expr nEbefore e_pt)
                    (λe. OPTION_BIND (ptree_Type nType ty_pt) (λty. SOME (Tannot e ty))))
             | e_pt::colon::ty_pt::v14::v15 => NONE)
          else if nt = mkNT nElogicAND then
            (case subs of
               [] => NONE
             | [t1] => ptree_Expr nEtyped t1
             | [t1; andt] => NONE
             | [t1; andt; t2] =>
               OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck andt AndalsoT))
                 (OPTION_BIND (ptree_Expr nElogicAND t1)
                    (λa1. OPTION_BIND (ptree_Expr nEtyped t2) (λa2. SOME (Log Andalso a1 a2))))
             | t1::andt::t2::v14::v15 => NONE)
          else if nt = mkNT nElogicOR then
            (case subs of
               [] => NONE
             | [t1] => ptree_Expr nElogicAND t1
             | [t1; ort] => NONE
             | [t1; ort; t2] =>
               OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck ort OrelseT))
                 (OPTION_BIND (ptree_Expr nElogicOR t1)
                    (λa1. OPTION_BIND (ptree_Expr nElogicAND t2) (λa2. SOME (Log Orelse a1 a2))))
             | t1::ort::t2::v14::v15 => NONE)
          else if nt = mkNT nEhandle then
            (case subs of
               [] => NONE
             | [pt] => ptree_Expr nElogicOR pt
             | [pt; handlet] => NONE
             | [pt; handlet; ent'] =>
               OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck handlet HandleT))
                 (OPTION_BIND (ptree_Expr nElogicOR pt) (λe. OPTION_BIND (ptree_PEs ent') (λpes. SOME (Handle e pes))))
             | pt::handlet::ent'::v14::v15 => NONE)
          else if nt = mkNT nE then
            (case subs of
               [] => NONE
             | [t] => ptree_Expr nEhandle t
             | [t; ept] =>
               OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck t RaiseT))
                 (OPTION_BIND (ptree_Expr nE ept) (λe. SOME (Raise e)))
             | [t; ept; arrowt] => NONE
             | [t; ept; arrowt; ent'] =>
               OPTION_CHOICE
                 (OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [t; arrowt] [FnT; DarrowT]))
                    (OPTION_BIND (ptree_Pattern nPattern ept)
                       (λp. OPTION_BIND (ptree_Expr nE ent') (λe. SOME (mkFun p e)))))
                 (OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [t; arrowt] [CaseT; OfT]))
                    (OPTION_BIND (ptree_Expr nE ept) (λe. OPTION_BIND (ptree_PEs ent') (λpes. SOME (Mat e pes)))))
             | [t; ept; arrowt; ent'; elset] => NONE
             | [t; ept; arrowt; ent'; elset; ee] =>
               OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [t; arrowt; elset] [IfT; ThenT; ElseT]))
                 (OPTION_BIND (ptree_Expr nE ept)
                    (λa1.
                       OPTION_BIND (ptree_Expr nE ent') (λa2. OPTION_BIND (ptree_Expr nE ee) (λa3. SOME (If a1 a2 a3)))))
             | t::ept::arrowt::ent'::elset::ee::v26::v27 => NONE)
          else NONE
        else NONE) (λe. SOME (bind_loc e (to_locs loc)))) ∧
  (∀nm ast.
     ptree_Exprlist nm ast =
     case ast of
       Lf v => NONE
     | Nd (mkNT nElist1,v5) [] => NONE
     | Nd (mkNT nElist1,v5) [sing] => OPTION_BIND (ptree_Expr nE sing) (λe. SOME [e])
     | Nd (mkNT nElist1,v5) [sing; ct] => NONE
     | Nd (mkNT nElist1,v5) [sing; ct; el1] =>
       OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck ct CommaT))
         (OPTION_BIND (ptree_Expr nE sing)
            (λfront. OPTION_BIND (ptree_Exprlist nElist1 el1) (λback. SOME (front::back))))
     | Nd (mkNT nElist1,v5) (sing::ct::el1::v14::v15) => NONE
     | Nd (mkNT nElist2,v5) [] => NONE
     | Nd (mkNT nElist2,v5) [e] => NONE
     | Nd (mkNT nElist2,v5) [e; ct] => NONE
     | Nd (mkNT nElist2,v5) [e; ct; el1] =>
       OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck ct CommaT))
         (OPTION_BIND (ptree_Expr nE e) (λfront. OPTION_BIND (ptree_Exprlist nElist1 el1) (λback. SOME (front::back))))
     | Nd (mkNT nElist2,v5) (e::ct::el1::v14::v15) => NONE
     | Nd (nt,v5) subs => NONE) ∧
  (∀ast.
     ptree_AndFDecls ast =
     case ast of
       Lf v => NONE
     | Nd (mkNT nAndFDecls,v5) [] => NONE
     | Nd (mkNT nAndFDecls,v5) [single] => OPTION_BIND (ptree_FDecl single) (λfdec. SOME [fdec])
     | Nd (mkNT nAndFDecls,v5) [single; andt] => NONE
     | Nd (mkNT nAndFDecls,v5) [single; andt; fdecpt] =>
       OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck andt AndT))
         (OPTION_BIND (ptree_AndFDecls single)
            (λfdecs. OPTION_BIND (ptree_FDecl fdecpt) (λfdec. SOME (fdecs ++ [fdec]))))
     | Nd (mkNT nAndFDecls,v5) (single::andt::fdecpt::v14::v15) => NONE
     | Nd (nt,v5) subs => NONE) ∧
  (∀ast.
     ptree_FDecl ast =
     case ast of
       Lf v => NONE
     | Nd (mkNT nFDecl,v5) [] => NONE
     | Nd (mkNT nFDecl,v5) [fname_pt] => NONE
     | Nd (mkNT nFDecl,v5) [fname_pt; pats_pt] => NONE
     | Nd (mkNT nFDecl,v5) [fname_pt; pats_pt; eqt] => NONE
     | Nd (mkNT nFDecl,v5) [fname_pt; pats_pt; eqt; body_pt] =>
       OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck eqt EqualsT))
         (OPTION_BIND (ptree_V fname_pt)
            (λfname.
               OPTION_BIND (ptree_PbaseList1 pats_pt)
                 (λps.
                    OPTION_BIND (oHD ps)
                      (λp1.
                         OPTION_BIND (ptree_Expr nE body_pt) (λbody0. SOME (fname,dePat p1 (FOLDR mkFun body0 (TL ps))))))))
     | Nd (mkNT nFDecl,v5) [fname_pt; pats_pt; eqt; body_pt; eqt'] => NONE
     | Nd (mkNT nFDecl,v5) [fname_pt; pats_pt; eqt; body_pt; eqt'; body_pt'] =>
       OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [eqt; eqt'] [ColonT; EqualsT]))
         (OPTION_BIND (ptree_V fname_pt)
            (λfname.
               OPTION_BIND (ptree_PbaseList1 pats_pt)
                 (λps.
                    OPTION_BIND (oHD ps)
                      (λp1.
                         OPTION_BIND (ptree_Expr nE body_pt')
                           (λbody0.
                              OPTION_BIND (ptree_Type nType body_pt)
                                (λty. SOME (fname,dePat p1 (FOLDR mkFun (Tannot body0 ty) (TL ps)))))))))
     | Nd (mkNT nFDecl,v5) (fname_pt::pats_pt::eqt::body_pt::eqt'::body_pt'::v26::v27) => NONE
     | Nd (nt,v5) subs => NONE) ∧
  (∀ptree.
     ptree_LetDecs ptree =
     case ptree of
       Lf v => NONE
     | Nd (nt,v5) args =>
       if nt ≠ mkNT nLetDecs then NONE
       else
         case args of
           [] => SOME []
         | [ld_pt] => NONE
         | [ld_pt; lds_pt] =>
           if tokcheck ld_pt SemicolonT then ptree_LetDecs lds_pt
           else OPTION_BIND (ptree_LetDec ld_pt) (λld. OPTION_BIND (ptree_LetDecs lds_pt) (λlds. SOME (ld::lds)))
         | ld_pt::lds_pt::v10::v11 => NONE) ∧
  (∀ptree.
     ptree_LetDec ptree =
     case ptree of
       Lf v => NONE
     | Nd (nt,locs) args =>
       if nt ≠ mkNT nLetDec then NONE
       else
         case args of
           [] => NONE
         | [funtok] => NONE
         | [funtok; andfdecls_pt] =>
           OPTION_CHOICE
             (OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck funtok FunT))
                (OPTION_BIND (ptree_AndFDecls andfdecls_pt) (λfds. SOME (LetFun fds))))
             (OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck funtok OpenT))
                (OPTION_BIND (ptree_ModPath andfdecls_pt) (λpath. SOME (LetOpen (to_locs locs) path))))
         | [funtok; andfdecls_pt; eqtok] => NONE
         | [funtok; andfdecls_pt; eqtok; e_pt] =>
           OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [funtok; eqtok] [ValT; EqualsT]))
             (OPTION_BIND (ptree_Pattern nPattern andfdecls_pt)
                (λp. OPTION_BIND (ptree_Expr nE e_pt) (λe. SOME (LetVal p e))))
         | funtok::andfdecls_pt::eqtok::e_pt::v18::v19 => NONE) ∧ (∀v1. ptree_PEs (Lf v1) = NONE) ∧
  (∀v2 nt args.
     ptree_PEs (Nd (nt,v2) args) =
     if nt ≠ mkNT nPEs then NONE
     else
       case args of
         [] => NONE
       | [pattern_pt] => NONE
       | [pattern_pt; arrow_pt] => NONE
       | [pattern_pt; arrow_pt; pe_pt] =>
         OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck arrow_pt DarrowT))
           (OPTION_BIND (ptree_Pattern nPattern pattern_pt)
              (λpat. OPTION_BIND (ptree_PE pe_pt) (λ(e,pes). SOME ((pat,e)::pes))))
       | pattern_pt::arrow_pt::pe_pt::v14::v15 => NONE) ∧ (∀v3. ptree_PE (Lf v3) = NONE) ∧
  (∀v4 nt args.
     ptree_PE (Nd (nt,v4) args) =
     if nt ≠ mkNT nPE then NONE
     else
       case args of
         [] => NONE
       | [eorraise_pt] => NONE
       | [eorraise_pt; pesfx_pt] =>
         OPTION_CHOICE
           (OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck eorraise_pt RaiseT))
              (OPTION_BIND (ptree_PE pesfx_pt) (λ(e,pes). SOME (Raise e,pes))))
           (OPTION_BIND (ptree_Expr nElogicOR eorraise_pt)
              (λe.
                 OPTION_BIND (ptree_PEsfx pesfx_pt)
                   (λ(handlep,pes). SOME (if handlep then (Handle e pes,[]) else (e,pes)))))
       | [eorraise_pt; pesfx_pt; arrowof_tok] => NONE
       | [eorraise_pt; pesfx_pt; arrowof_tok; last_pt] =>
         OPTION_CHOICE
           (OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [eorraise_pt; arrowof_tok] [FnT; DarrowT]))
              (OPTION_BIND (ptree_Pattern nPattern pesfx_pt)
                 (λpat. OPTION_BIND (ptree_Expr nE last_pt) (λe. SOME (mkFun pat e,[])))))
           (OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [eorraise_pt; arrowof_tok] [CaseT; OfT]))
              (OPTION_BIND (ptree_Expr nE pesfx_pt) (λe. OPTION_BIND (ptree_PEs last_pt) (λpes. SOME (Mat e pes,[])))))
       | [eorraise_pt; pesfx_pt; arrowof_tok; last_pt; elsetok] => NONE
       | [eorraise_pt; pesfx_pt; arrowof_tok; last_pt; elsetok; else_pt] =>
         OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [eorraise_pt; arrowof_tok; elsetok] [IfT; ThenT; ElseT]))
           (OPTION_BIND (ptree_Expr nE pesfx_pt)
              (λge.
                 OPTION_BIND (ptree_Expr nE last_pt)
                   (λte. OPTION_BIND (ptree_PE else_pt) (λ(ee,rest). SOME (If ge te ee,rest)))))
       | eorraise_pt::pesfx_pt::arrowof_tok::last_pt::elsetok::else_pt::v26::v27 => NONE) ∧
  (∀v5. ptree_PEsfx (Lf v5) = NONE) ∧
  (∀v6 nt args.
     ptree_PEsfx (Nd (nt,v6) args) =
     if nt ≠ mkNT nPEsfx then NONE
     else
       case args of
         [] => SOME (F,[])
       | [handlebar_tok] => NONE
       | [handlebar_tok; pes_pt] =>
         OPTION_CHOICE
           (OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck handlebar_tok HandleT))
              (OPTION_BIND (ptree_PEs pes_pt) (λpes. SOME (T,pes))))
           (OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck handlebar_tok BarT))
              (OPTION_BIND (ptree_PEs pes_pt) (λpes. SOME (F,pes))))
       | handlebar_tok::pes_pt::v10::v11 => NONE) ∧ (∀v7. ptree_Eseq (Lf v7) = NONE) ∧
  ∀v8 nt args.
    ptree_Eseq (Nd (nt,v8) args) =
    if nt ≠ mkNT nEseq then NONE
    else
      case args of
        [] => NONE
      | [single] => OPTION_BIND (ptree_Expr nE single) (λe. SOME [e])
      | [single; semi] => NONE
      | [single; semi; seq_pt] =>
        OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck semi SemicolonT))
          (OPTION_BIND (ptree_Expr nE single) (λe. OPTION_BIND (ptree_Eseq seq_pt) (λseq. SOME (e::seq))))
      | single::semi::seq_pt::v14::v15 => NONE
-/
theorem ptree_Expr_def' :
  (∀ v0 ent, ptree_Expr ent (grammar.parsetree.Lf v0) = none) ∧
  (∀ subs nt loc ent, ptree_Expr ent (grammar.parsetree.Nd (nt, loc) subs) = Option.bind (option.OPTION_IGNORE_BIND (option.OPTION_GUARD (nt = mkNT ent)) (if nt = mkNT nEbase then
    (match subs with
      | [] => none
      | [lpart] => 
        option.OPTION_CHOICE (option.OPTION_CHOICE (option.OPTION_CHOICE (ptree_Eliteral lpart) (Option.bind (ptree_FQV lpart) (fun s => some (ast.Var s)))) (Option.bind (ptree_ConstructorName lpart) (fun cname => some (_root_.ast.exp.Con (some cname) [])))) (ptree_Expr nEtuple lpart)
      | [lpart, pt] => 
        (if tokcheckl [lpart, pt] [tokens.token.LparT, tokens.token.RparT] then
          some (_root_.ast.exp.Con none [])
        else
          if tokcheckl [lpart, pt] [tokens.token.LbrackT, tokens.token.RbrackT] then
            some (_root_.ast.exp.Con (some («namespace».id.Short (mlstring.ofString "[]"))) [])
          else
            option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheck lpart tokens.token.OpT)) (ptree_OpID pt))
      | [lpart, pt, rpart] => 
        (if tokcheck lpart tokens.token.LparT then
          option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheck rpart tokens.token.RparT)) (Option.bind (ptree_Eseq pt) (fun eseq => Eseq_encode eseq))
        else
          option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheckl [lpart, rpart] [tokens.token.LbrackT, tokens.token.RbrackT])) (Option.bind (ptree_Exprlist nElist1 pt) (fun elist => some (List.foldr (fun e acc => _root_.ast.exp.Con (some («namespace».id.Short (mlstring.ofString "::"))) [e, acc]) (_root_.ast.exp.Con (some («namespace».id.Short (mlstring.ofString "[]"))) []) elist))))
      | [lpart, pt, rpart, ept] => none
      | [lpart, pt, rpart, ept, endt] => 
        option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheckl [lpart, rpart, endt] [tokens.token.LetT, tokens.token.InT, tokens.token.EndT])) (Option.bind (ptree_LetDecs pt) (fun letdecs => Option.bind (ptree_Eseq ept) (fun eseq => Option.bind (Eseq_encode eseq) (fun e => some (List.foldr let_dec_exp e letdecs)))))
      | lpart :: pt :: rpart :: ept :: endt :: v22 :: v23 => none)
  else
    if nt = mkNT nEapp then
      (match subs with
        | [] => none
        | [t1] => ptree_Expr nEbase t1
        | [t1, t2] => 
          Option.bind (ptree_Expr nEapp t1) (fun a1 => Option.bind (ptree_Expr nEbase t2) (fun a2 => some (mkAst_App a1 a2)))
        | t1 :: t2 :: v10 :: v11 => none)
    else
      if nt = mkNT nEtuple then
        (match subs with
          | [] => none
          | [lpart] => none
          | [lpart, el2] => none
          | [lpart, el2, rpart] => 
            option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheckl [lpart, rpart] [tokens.token.LparT, tokens.token.RparT])) (Option.bind (ptree_Exprlist nElist2 el2) (fun es => some (_root_.ast.exp.Con none es)))
          | lpart :: el2 :: rpart :: v14 :: v15 => none)
      else
        if nt = mkNT nEmult then
          (match subs with
            | [] => none
            | [t1] => ptree_Expr nEapp t1
            | [t1, opt] => none
            | [t1, opt, t2] => 
              Option.bind (ptree_Expr nEmult t1) (fun a1 => Option.bind (ptree_Op opt) (fun a_op => Option.bind (ptree_Expr nEapp t2) (fun a2 => some (mk_binop a_op a1 a2))))
            | t1 :: opt :: t2 :: v14 :: v15 => none)
        else
          if nt = mkNT nEadd then
            (match subs with
              | [] => none
              | [t1] => ptree_Expr nEmult t1
              | [t1, opt] => none
              | [t1, opt, t2] => 
                Option.bind (ptree_Expr nEadd t1) (fun a1 => Option.bind (ptree_Op opt) (fun a_op => Option.bind (ptree_Expr nEmult t2) (fun a2 => some (mk_binop a_op a1 a2))))
              | t1 :: opt :: t2 :: v14 :: v15 => none)
          else
            if nt = mkNT nElistop then
              (match subs with
                | [] => none
                | [t1] => ptree_Expr nEadd t1
                | [t1, opt] => none
                | [t1, opt, t2] => 
                  Option.bind (ptree_Expr nEadd t1) (fun a1 => Option.bind (ptree_Op opt) (fun a_op => Option.bind (ptree_Expr nElistop t2) (fun a2 => some (mk_binop a_op a1 a2))))
                | t1 :: opt :: t2 :: v14 :: v15 => none)
            else
              if nt = mkNT nErel then
                (match subs with
                  | [] => none
                  | [t1] => ptree_Expr nElistop t1
                  | [t1, opt] => none
                  | [t1, opt, t2] => 
                    Option.bind (ptree_Expr nErel t1) (fun a1 => Option.bind (ptree_Op opt) (fun a_op => Option.bind (ptree_Expr nElistop t2) (fun a2 => some (mk_binop a_op a1 a2))))
                  | t1 :: opt :: t2 :: v14 :: v15 => none)
              else
                if nt = mkNT nEcomp then
                  (match subs with
                    | [] => none
                    | [t1] => ptree_Expr nErel t1
                    | [t1, opt] => none
                    | [t1, opt, t2] => 
                      Option.bind (ptree_Expr nEcomp t1) (fun a1 => Option.bind (ptree_Op opt) (fun a_op => Option.bind (ptree_Expr nErel t2) (fun a2 => some (mk_binop a_op a1 a2))))
                    | t1 :: opt :: t2 :: v14 :: v15 => none)
                else
                  if nt = mkNT nEbefore then
                    (match subs with
                      | [] => none
                      | [t1] => ptree_Expr nEcomp t1
                      | [t1, opt] => none
                      | [t1, opt, t2] => 
                        option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheck opt (tokens.token.AlphaT (mlstring.ofString "before")))) (Option.bind (ptree_Expr nEbefore t1) (fun a1 => Option.bind (ptree_Expr nEcomp t2) (fun a2 => some (mk_binop («namespace».id.Short (mlstring.ofString "before")) a1 a2))))
                      | t1 :: opt :: t2 :: v14 :: v15 => none)
                  else
                    if nt = mkNT nEtyped then
                      (match subs with
                        | [] => none
                        | [e_pt] => ptree_Expr nEbefore e_pt
                        | [e_pt, colon] => none
                        | [e_pt, colon, ty_pt] => 
                          option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheck colon tokens.token.ColonT)) (Option.bind (ptree_Expr nEbefore e_pt) (fun e => Option.bind (ptree_Type nType ty_pt) (fun ty => some (_root_.ast.exp.Tannot e ty))))
                        | e_pt :: colon :: ty_pt :: v14 :: v15 => none)
                    else
                      if nt = mkNT nElogicAND then
                        (match subs with
                          | [] => none
                          | [t1] => ptree_Expr nEtyped t1
                          | [t1, andt] => none
                          | [t1, andt, t2] => 
                            option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheck andt tokens.token.AndalsoT)) (Option.bind (ptree_Expr nElogicAND t1) (fun a1 => Option.bind (ptree_Expr nEtyped t2) (fun a2 => some (_root_.ast.exp.Log _root_.ast.lop.Andalso a1 a2))))
                          | t1 :: andt :: t2 :: v14 :: v15 => none)
                      else
                        if nt = mkNT nElogicOR then
                          (match subs with
                            | [] => none
                            | [t1] => ptree_Expr nElogicAND t1
                            | [t1, ort] => none
                            | [t1, ort, t2] => 
                              option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheck ort tokens.token.OrelseT)) (Option.bind (ptree_Expr nElogicOR t1) (fun a1 => Option.bind (ptree_Expr nElogicAND t2) (fun a2 => some (_root_.ast.exp.Log _root_.ast.lop.Orelse a1 a2))))
                            | t1 :: ort :: t2 :: v14 :: v15 => none)
                        else
                          if nt = mkNT nEhandle then
                            (match subs with
                              | [] => none
                              | [pt] => ptree_Expr nElogicOR pt
                              | [pt, handlet] => none
                              | [pt, handlet, ent'] => 
                                option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheck handlet tokens.token.HandleT)) (Option.bind (ptree_Expr nElogicOR pt) (fun e => Option.bind (ptree_PEs ent') (fun pes => some (_root_.ast.exp.Handle e pes))))
                              | pt :: handlet :: ent' :: v14 :: v15 => none)
                          else
                            option.OPTION_IGNORE_BIND (option.OPTION_GUARD (nt = mkNT nE)) (match subs with
                              | [] => none
                              | [t] => ptree_Expr nEhandle t
                              | [t, ept] => 
                                option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheck t tokens.token.RaiseT)) (Option.bind (ptree_Expr nE ept) (fun e => some (_root_.ast.exp.Raise e)))
                              | [t, ept, arrowt] => none
                              | [t, ept, arrowt, ent'] => 
                                option.OPTION_CHOICE (option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheckl [t, arrowt] [tokens.token.FnT, tokens.token.DarrowT])) (Option.bind (ptree_Pattern nPattern ept) (fun p => Option.bind (ptree_Expr nE ent') (fun e => some (mkFun p e))))) (option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheckl [t, arrowt] [tokens.token.CaseT, tokens.token.OfT])) (Option.bind (ptree_Expr nE ept) (fun e => Option.bind (ptree_PEs ent') (fun pes => some (_root_.ast.exp.Mat e pes)))))
                              | [t, ept, arrowt, ent', elset] => none
                              | [t, ept, arrowt, ent', elset, ee] => 
                                option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheckl [t, arrowt, elset] [tokens.token.IfT, tokens.token.ThenT, tokens.token.ElseT])) (Option.bind (ptree_Expr nE ept) (fun a1 => Option.bind (ptree_Expr nE ent') (fun a2 => Option.bind (ptree_Expr nE ee) (fun a3 => some (_root_.ast.exp.If a1 a2 a3)))))
                              | t :: ept :: arrowt :: ent' :: elset :: ee :: v26 :: v27 => none))) (fun e => some (bind_loc e (to_locs loc)))) ∧
  (∀ nm ast, ptree_Exprlist nm ast = (match ast with
    | grammar.parsetree.Lf v => none
    | grammar.parsetree.Nd (Sum.inl nElist1, v5) [] => none
    | grammar.parsetree.Nd (Sum.inl nElist1, v5) [sing] => Option.bind (ptree_Expr nE sing) (fun e => some [e])
    | grammar.parsetree.Nd (Sum.inl nElist1, v5) [sing, ct] => none
    | grammar.parsetree.Nd (Sum.inl nElist1, v5) [sing, ct, el1] => 
      option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheck ct tokens.token.CommaT)) (Option.bind (ptree_Expr nE sing) (fun front => Option.bind (ptree_Exprlist nElist1 el1) (fun back => some (front :: back))))
    | grammar.parsetree.Nd (Sum.inl nElist1, v5) (sing :: ct :: el1 :: v14 :: v15) => none
    | grammar.parsetree.Nd (Sum.inl nElist2, v5) [] => none
    | grammar.parsetree.Nd (Sum.inl nElist2, v5) [e] => none
    | grammar.parsetree.Nd (Sum.inl nElist2, v5) [e, ct] => none
    | grammar.parsetree.Nd (Sum.inl nElist2, v5) [e, ct, el1] => 
      option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheck ct tokens.token.CommaT)) (Option.bind (ptree_Expr nE e) (fun front => Option.bind (ptree_Exprlist nElist1 el1) (fun back => some (front :: back))))
    | grammar.parsetree.Nd (Sum.inl nElist2, v5) (e :: ct :: el1 :: v14 :: v15) => none
    | grammar.parsetree.Nd (nt, v5) subs => none)) ∧
  (∀ ast, ptree_AndFDecls ast = (match ast with
    | grammar.parsetree.Lf v => none
    | grammar.parsetree.Nd (Sum.inl nAndFDecls, v5) [] => none
    | grammar.parsetree.Nd (Sum.inl nAndFDecls, v5) [single] => Option.bind (ptree_FDecl single) (fun fdec => some [fdec])
    | grammar.parsetree.Nd (Sum.inl nAndFDecls, v5) [single, andt] => none
    | grammar.parsetree.Nd (Sum.inl nAndFDecls, v5) [single, andt, fdecpt] => 
      option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheck andt tokens.token.AndT)) (Option.bind (ptree_AndFDecls single) (fun fdecs => Option.bind (ptree_FDecl fdecpt) (fun fdec => some (fdecs ++ [fdec]))))
    | grammar.parsetree.Nd (Sum.inl nAndFDecls, v5) (single :: andt :: fdecpt :: v14 :: v15) => none
    | grammar.parsetree.Nd (nt, v5) subs => none)) ∧
  (∀ ast, ptree_FDecl ast = (match ast with
    | grammar.parsetree.Lf v => none
    | grammar.parsetree.Nd (Sum.inl nFDecl, v5) [] => none
    | grammar.parsetree.Nd (Sum.inl nFDecl, v5) [fname_pt] => none
    | grammar.parsetree.Nd (Sum.inl nFDecl, v5) [fname_pt, pats_pt] => none
    | grammar.parsetree.Nd (Sum.inl nFDecl, v5) [fname_pt, pats_pt, eqt] => none
    | grammar.parsetree.Nd (Sum.inl nFDecl, v5) [fname_pt, pats_pt, eqt, body_pt] => 
      option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheck eqt tokens.token.EqualsT)) (Option.bind (ptree_V fname_pt) (fun fname => Option.bind (ptree_PbaseList1 pats_pt) (fun ps => Option.bind (List.head? ps) (fun p1 => Option.bind (ptree_Expr nE body_pt) (fun body0 => some (fname, dePat p1 (List.foldr mkFun body0 (List.tail ps))))))))
    | grammar.parsetree.Nd (Sum.inl nFDecl, v5) [fname_pt, pats_pt, eqt, body_pt, eqt'] => none
    | grammar.parsetree.Nd (Sum.inl nFDecl, v5) [fname_pt, pats_pt, eqt, body_pt, eqt', body_pt'] => 
      option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheckl [eqt, eqt'] [tokens.token.ColonT, tokens.token.EqualsT])) (Option.bind (ptree_V fname_pt) (fun fname => Option.bind (ptree_PbaseList1 pats_pt) (fun ps => Option.bind (List.head? ps) (fun p1 => Option.bind (ptree_Expr nE body_pt') (fun body0 => Option.bind (ptree_Type nType body_pt) (fun ty => some (fname, dePat p1 (List.foldr mkFun (_root_.ast.exp.Tannot body0 ty) (List.tail ps)))))))))
    | grammar.parsetree.Nd (Sum.inl nFDecl, v5) (fname_pt :: pats_pt :: eqt :: body_pt :: eqt' :: body_pt' :: v26 :: v27) => none
    | grammar.parsetree.Nd (nt, v5) subs => none)) ∧
  (∀ ptree, ptree_LetDecs ptree = (match ptree with
    | grammar.parsetree.Lf v => none
    | grammar.parsetree.Nd (nt, v5) args => 
      (if nt ≠ mkNT nLetDecs then
        none
      else
        (match args with
          | [] => some []
          | [ld_pt] => none
          | [ld_pt, lds_pt] => 
            (if tokcheck ld_pt tokens.token.SemicolonT then
              ptree_LetDecs lds_pt
            else
              Option.bind (ptree_LetDec ld_pt) (fun ld => Option.bind (ptree_LetDecs lds_pt) (fun lds => some (ld :: lds))))
          | ld_pt :: lds_pt :: v10 :: v11 => none)))) ∧
  (∀ ptree, ptree_LetDec ptree = (match ptree with
    | grammar.parsetree.Lf v => none
    | grammar.parsetree.Nd (nt, locs) args => 
      (if nt ≠ mkNT nLetDec then
        none
      else
        (match args with
          | [] => none
          | [funtok] => none
          | [funtok, andfdecls_pt] => 
            option.OPTION_CHOICE (option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheck funtok tokens.token.FunT)) (Option.bind (ptree_AndFDecls andfdecls_pt) (fun fds => some (let_dec.LetFun fds)))) (option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheck funtok tokens.token.OpenT)) (Option.bind (ptree_ModPath andfdecls_pt) (fun path => some (let_dec.LetOpen (to_locs locs) path))))
          | [funtok, andfdecls_pt, eqtok] => none
          | [funtok, andfdecls_pt, eqtok, e_pt] => 
            option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheckl [funtok, eqtok] [tokens.token.ValT, tokens.token.EqualsT])) (Option.bind (ptree_Pattern nPattern andfdecls_pt) (fun p => Option.bind (ptree_Expr nE e_pt) (fun e => some (let_dec.LetVal p e))))
          | funtok :: andfdecls_pt :: eqtok :: e_pt :: v18 :: v19 => none)))) ∧
  (∀ v1, ptree_PEs (grammar.parsetree.Lf v1) = none) ∧
  (∀ v2 nt args, ptree_PEs (grammar.parsetree.Nd (nt, v2) args) = (if nt ≠ mkNT nPEs then
    none
  else
    (match args with
      | [] => none
      | [pattern_pt] => none
      | [pattern_pt, arrow_pt] => none
      | [pattern_pt, arrow_pt, pe_pt] => 
        option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheck arrow_pt tokens.token.DarrowT)) (Option.bind (ptree_Pattern nPattern pattern_pt) (fun pat => Option.bind (ptree_PE pe_pt) (fun | (e, pes) => some ((pat, e) :: pes))))
      | pattern_pt :: arrow_pt :: pe_pt :: v14 :: v15 => none))) ∧
  (∀ v3, ptree_PE (grammar.parsetree.Lf v3) = none) ∧
  (∀ v4 nt args, ptree_PE (grammar.parsetree.Nd (nt, v4) args) = (if nt ≠ mkNT nPE then
    none
  else
    (match args with
      | [] => none
      | [eorraise_pt] => none
      | [eorraise_pt, pesfx_pt] => 
        option.OPTION_CHOICE (option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheck eorraise_pt tokens.token.RaiseT)) (Option.bind (ptree_PE pesfx_pt) (fun | (e, pes) => some (_root_.ast.exp.Raise e, pes)))) (Option.bind (ptree_Expr nElogicOR eorraise_pt) (fun e => Option.bind (ptree_PEsfx pesfx_pt) (fun | (handlep, pes) => some (if handlep then (_root_.ast.exp.Handle e pes, []) else (e, pes)))))
      | [eorraise_pt, pesfx_pt, arrowof_tok] => none
      | [eorraise_pt, pesfx_pt, arrowof_tok, last_pt] => 
        option.OPTION_CHOICE (option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheckl [eorraise_pt, arrowof_tok] [tokens.token.FnT, tokens.token.DarrowT])) (Option.bind (ptree_Pattern nPattern pesfx_pt) (fun pat => Option.bind (ptree_Expr nE last_pt) (fun e => some (mkFun pat e, []))))) (option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheckl [eorraise_pt, arrowof_tok] [tokens.token.CaseT, tokens.token.OfT])) (Option.bind (ptree_Expr nE pesfx_pt) (fun e => Option.bind (ptree_PEs last_pt) (fun pes => some (_root_.ast.exp.Mat e pes, [])))))
      | [eorraise_pt, pesfx_pt, arrowof_tok, last_pt, elsetok] => none
      | [eorraise_pt, pesfx_pt, arrowof_tok, last_pt, elsetok, else_pt] => 
        option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheckl [eorraise_pt, arrowof_tok, elsetok] [tokens.token.IfT, tokens.token.ThenT, tokens.token.ElseT])) (Option.bind (ptree_Expr nE pesfx_pt) (fun ge => Option.bind (ptree_Expr nE last_pt) (fun te => Option.bind (ptree_PE else_pt) (fun | (ee, rest) => some (_root_.ast.exp.If ge te ee, rest)))))
      | eorraise_pt :: pesfx_pt :: arrowof_tok :: last_pt :: elsetok :: else_pt :: v26 :: v27 => none))) ∧
  (∀ v5, ptree_PEsfx (grammar.parsetree.Lf v5) = none) ∧
  (∀ v6 nt args, ptree_PEsfx (grammar.parsetree.Nd (nt, v6) args) = (if nt ≠ mkNT nPEsfx then
    none
  else
    (match args with
      | [] => some (false, [])
      | [handlebar_tok] => none
      | [handlebar_tok, pes_pt] => 
        option.OPTION_CHOICE (option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheck handlebar_tok tokens.token.HandleT)) (Option.bind (ptree_PEs pes_pt) (fun pes => some (true, pes)))) (option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheck handlebar_tok tokens.token.BarT)) (Option.bind (ptree_PEs pes_pt) (fun pes => some (false, pes))))
      | handlebar_tok :: pes_pt :: v10 :: v11 => none))) ∧
  (∀ v7, ptree_Eseq (grammar.parsetree.Lf v7) = none) ∧
  (∀ v8 nt args, ptree_Eseq (grammar.parsetree.Nd (nt, v8) args) = (if nt ≠ mkNT nEseq then
    none
  else
    (match args with
      | [] => none
      | [single] => Option.bind (ptree_Expr nE single) (fun e => some [e])
      | [single, semi] => none
      | [single, semi, seq_pt] => 
        option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheck semi tokens.token.SemicolonT)) (Option.bind (ptree_Expr nE single) (fun e => Option.bind (ptree_Eseq seq_pt) (fun seq => some (e :: seq))))
      | single :: semi :: seq_pt :: v14 :: v15 => none))) := by sorry

/- HOL4:
(ptree_Expr nEbase (Lf l) = NONE ∧
   ptree_Expr nEbase (Nd (nt,l) args) =
   OPTION_BIND
     (OPTION_IGNORE_BIND (OPTION_GUARD (nt = mkNT nEbase))
        (case args of
           [] => NONE
         | [lpart] =>
           OPTION_CHOICE
             (OPTION_CHOICE (OPTION_CHOICE (ptree_Eliteral lpart) (OPTION_BIND (ptree_FQV lpart) (λs. SOME (Var s))))
                (OPTION_BIND (ptree_ConstructorName lpart) (λcname. SOME (Con (SOME cname) []))))
             (ptree_Expr nEtuple lpart)
         | [lpart; pt] =>
           if tokcheckl [lpart; pt] [LparT; RparT] then SOME (Con NONE [])
           else if tokcheckl [lpart; pt] [LbrackT; RbrackT] then SOME (Con (SOME (Short «[]»)) [])
           else OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck lpart OpT)) (ptree_OpID pt)
         | [lpart; pt; rpart] =>
           if tokcheck lpart LparT then
             OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck rpart RparT))
               (OPTION_BIND (ptree_Eseq pt) (λeseq. Eseq_encode eseq))
           else
             OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [lpart; rpart] [LbrackT; RbrackT]))
               (OPTION_BIND (ptree_Exprlist nElist1 pt)
                  (λelist. SOME (FOLDR (λe acc. Con (SOME (Short «::»)) [e; acc]) (Con (SOME (Short «[]»)) []) elist)))
         | [lpart; pt; rpart; ept] => NONE
         | [lpart; pt; rpart; ept; endt] =>
           OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [lpart; rpart; endt] [LetT; InT; EndT]))
             (OPTION_BIND (ptree_LetDecs pt)
                (λletdecs.
                   OPTION_BIND (ptree_Eseq ept)
                     (λeseq. OPTION_BIND (Eseq_encode eseq) (λe. SOME (FOLDR let_dec_exp e letdecs)))))
         | lpart::pt::rpart::ept::endt::v22::v23 => NONE)) (λe. SOME (bind_loc e (to_locs l)))) ∧
  (ptree_Expr nEtuple (Lf l) = NONE ∧
   ptree_Expr nEtuple (Nd (nt,l) args) =
   OPTION_BIND
     (OPTION_IGNORE_BIND (OPTION_GUARD (nt = mkNT nEtuple))
        (case args of
           [] => NONE
         | [lpart] => NONE
         | [lpart; el2] => NONE
         | [lpart; el2; rpart] =>
           OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [lpart; rpart] [LparT; RparT]))
             (OPTION_BIND (ptree_Exprlist nElist2 el2) (λes. SOME (Con NONE es)))
         | lpart::el2::rpart::v14::v15 => NONE)) (λe. SOME (bind_loc e (to_locs l)))) ∧
  (ptree_Expr nElist2 (Lf l) = NONE ∧
   ptree_Expr nElist2 (Nd (nt,l) args) =
   OPTION_BIND (OPTION_IGNORE_BIND (OPTION_GUARD (nt = mkNT nElist2)) NONE) (λe. SOME (bind_loc e (to_locs l)))) ∧
  (ptree_Expr nElist1 (Lf l) = NONE ∧
   ptree_Expr nElist1 (Nd (nt,l) args) =
   OPTION_BIND (OPTION_IGNORE_BIND (OPTION_GUARD (nt = mkNT nElist1)) NONE) (λe. SOME (bind_loc e (to_locs l)))) ∧
  (ptree_Expr nEapp (Lf l) = NONE ∧
   ptree_Expr nEapp (Nd (nt,l) args) =
   OPTION_BIND
     (OPTION_IGNORE_BIND (OPTION_GUARD (nt = mkNT nEapp))
        (case args of
           [] => NONE
         | [t1] => ptree_Expr nEbase t1
         | [t1; t2] =>
           OPTION_BIND (ptree_Expr nEapp t1) (λa1. OPTION_BIND (ptree_Expr nEbase t2) (λa2. SOME (mkAst_App a1 a2)))
         | t1::t2::v10::v11 => NONE)) (λe. SOME (bind_loc e (to_locs l)))) ∧
  (ptree_Expr nEmult (Lf l) = NONE ∧
   ptree_Expr nEmult (Nd (nt,l) args) =
   OPTION_BIND
     (OPTION_IGNORE_BIND (OPTION_GUARD (nt = mkNT nEmult))
        (case args of
           [] => NONE
         | [t1] => ptree_Expr nEapp t1
         | [t1; opt] => NONE
         | [t1; opt; t2] =>
           OPTION_BIND (ptree_Expr nEmult t1)
             (λa1.
                OPTION_BIND (ptree_Op opt) (λa_op. OPTION_BIND (ptree_Expr nEapp t2) (λa2. SOME (mk_binop a_op a1 a2))))
         | t1::opt::t2::v14::v15 => NONE)) (λe. SOME (bind_loc e (to_locs l)))) ∧
  (ptree_Expr nEadd (Lf l) = NONE ∧
   ptree_Expr nEadd (Nd (nt,l) args) =
   OPTION_BIND
     (OPTION_IGNORE_BIND (OPTION_GUARD (nt = mkNT nEadd))
        (case args of
           [] => NONE
         | [t1] => ptree_Expr nEmult t1
         | [t1; opt] => NONE
         | [t1; opt; t2] =>
           OPTION_BIND (ptree_Expr nEadd t1)
             (λa1.
                OPTION_BIND (ptree_Op opt) (λa_op. OPTION_BIND (ptree_Expr nEmult t2) (λa2. SOME (mk_binop a_op a1 a2))))
         | t1::opt::t2::v14::v15 => NONE)) (λe. SOME (bind_loc e (to_locs l)))) ∧
  (ptree_Expr nElistop (Lf l) = NONE ∧
   ptree_Expr nElistop (Nd (nt,l) args) =
   OPTION_BIND
     (OPTION_IGNORE_BIND (OPTION_GUARD (nt = mkNT nElistop))
        (case args of
           [] => NONE
         | [t1] => ptree_Expr nEadd t1
         | [t1; opt] => NONE
         | [t1; opt; t2] =>
           OPTION_BIND (ptree_Expr nEadd t1)
             (λa1.
                OPTION_BIND (ptree_Op opt)
                  (λa_op. OPTION_BIND (ptree_Expr nElistop t2) (λa2. SOME (mk_binop a_op a1 a2))))
         | t1::opt::t2::v14::v15 => NONE)) (λe. SOME (bind_loc e (to_locs l)))) ∧
  (ptree_Expr nErel (Lf l) = NONE ∧
   ptree_Expr nErel (Nd (nt,l) args) =
   OPTION_BIND
     (OPTION_IGNORE_BIND (OPTION_GUARD (nt = mkNT nErel))
        (case args of
           [] => NONE
         | [t1] => ptree_Expr nElistop t1
         | [t1; opt] => NONE
         | [t1; opt; t2] =>
           OPTION_BIND (ptree_Expr nErel t1)
             (λa1.
                OPTION_BIND (ptree_Op opt)
                  (λa_op. OPTION_BIND (ptree_Expr nElistop t2) (λa2. SOME (mk_binop a_op a1 a2))))
         | t1::opt::t2::v14::v15 => NONE)) (λe. SOME (bind_loc e (to_locs l)))) ∧
  (ptree_Expr nEcomp (Lf l) = NONE ∧
   ptree_Expr nEcomp (Nd (nt,l) args) =
   OPTION_BIND
     (OPTION_IGNORE_BIND (OPTION_GUARD (nt = mkNT nEcomp))
        (case args of
           [] => NONE
         | [t1] => ptree_Expr nErel t1
         | [t1; opt] => NONE
         | [t1; opt; t2] =>
           OPTION_BIND (ptree_Expr nEcomp t1)
             (λa1.
                OPTION_BIND (ptree_Op opt) (λa_op. OPTION_BIND (ptree_Expr nErel t2) (λa2. SOME (mk_binop a_op a1 a2))))
         | t1::opt::t2::v14::v15 => NONE)) (λe. SOME (bind_loc e (to_locs l)))) ∧
  (ptree_Expr nEbefore (Lf l) = NONE ∧
   ptree_Expr nEbefore (Nd (nt,l) args) =
   OPTION_BIND
     (OPTION_IGNORE_BIND (OPTION_GUARD (nt = mkNT nEbefore))
        (case args of
           [] => NONE
         | [t1] => ptree_Expr nEcomp t1
         | [t1; opt] => NONE
         | [t1; opt; t2] =>
           OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck opt (AlphaT «before»)))
             (OPTION_BIND (ptree_Expr nEbefore t1)
                (λa1. OPTION_BIND (ptree_Expr nEcomp t2) (λa2. SOME (mk_binop (Short «before») a1 a2))))
         | t1::opt::t2::v14::v15 => NONE)) (λe. SOME (bind_loc e (to_locs l)))) ∧
  (ptree_Expr nEtyped (Lf l) = NONE ∧
   ptree_Expr nEtyped (Nd (nt,l) args) =
   OPTION_BIND
     (OPTION_IGNORE_BIND (OPTION_GUARD (nt = mkNT nEtyped))
        (case args of
           [] => NONE
         | [e_pt] => ptree_Expr nEbefore e_pt
         | [e_pt; colon] => NONE
         | [e_pt; colon; ty_pt] =>
           OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck colon ColonT))
             (OPTION_BIND (ptree_Expr nEbefore e_pt)
                (λe. OPTION_BIND (ptree_Type nType ty_pt) (λty. SOME (Tannot e ty))))
         | e_pt::colon::ty_pt::v14::v15 => NONE)) (λe. SOME (bind_loc e (to_locs l)))) ∧
  (ptree_Expr nElogicAND (Lf l) = NONE ∧
   ptree_Expr nElogicAND (Nd (nt,l) args) =
   OPTION_BIND
     (OPTION_IGNORE_BIND (OPTION_GUARD (nt = mkNT nElogicAND))
        (case args of
           [] => NONE
         | [t1] => ptree_Expr nEtyped t1
         | [t1; andt] => NONE
         | [t1; andt; t2] =>
           OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck andt AndalsoT))
             (OPTION_BIND (ptree_Expr nElogicAND t1)
                (λa1. OPTION_BIND (ptree_Expr nEtyped t2) (λa2. SOME (Log Andalso a1 a2))))
         | t1::andt::t2::v14::v15 => NONE)) (λe. SOME (bind_loc e (to_locs l)))) ∧
  (ptree_Expr nElogicOR (Lf l) = NONE ∧
   ptree_Expr nElogicOR (Nd (nt,l) args) =
   OPTION_BIND
     (OPTION_IGNORE_BIND (OPTION_GUARD (nt = mkNT nElogicOR))
        (case args of
           [] => NONE
         | [t1] => ptree_Expr nElogicAND t1
         | [t1; ort] => NONE
         | [t1; ort; t2] =>
           OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck ort OrelseT))
             (OPTION_BIND (ptree_Expr nElogicOR t1)
                (λa1. OPTION_BIND (ptree_Expr nElogicAND t2) (λa2. SOME (Log Orelse a1 a2))))
         | t1::ort::t2::v14::v15 => NONE)) (λe. SOME (bind_loc e (to_locs l)))) ∧
  (ptree_Expr nEhandle (Lf l) = NONE ∧
   ptree_Expr nEhandle (Nd (nt,l) args) =
   OPTION_BIND
     (OPTION_IGNORE_BIND (OPTION_GUARD (nt = mkNT nEhandle))
        (case args of
           [] => NONE
         | [pt] => ptree_Expr nElogicOR pt
         | [pt; handlet] => NONE
         | [pt; handlet; ent'] =>
           OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck handlet HandleT))
             (OPTION_BIND (ptree_Expr nElogicOR pt) (λe. OPTION_BIND (ptree_PEs ent') (λpes. SOME (Handle e pes))))
         | pt::handlet::ent'::v14::v15 => NONE)) (λe. SOME (bind_loc e (to_locs l)))) ∧ ptree_Expr nE (Lf l) = NONE ∧
  ptree_Expr nE (Nd (nt,l) args) =
  OPTION_BIND
    (OPTION_IGNORE_BIND (OPTION_GUARD (nt = mkNT nE))
       (case args of
          [] => NONE
        | [t] => ptree_Expr nEhandle t
        | [t; ept] =>
          OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck t RaiseT)) (OPTION_BIND (ptree_Expr nE ept) (λe. SOME (Raise e)))
        | [t; ept; arrowt] => NONE
        | [t; ept; arrowt; ent'] =>
          OPTION_CHOICE
            (OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [t; arrowt] [FnT; DarrowT]))
               (OPTION_BIND (ptree_Pattern nPattern ept) (λp. OPTION_BIND (ptree_Expr nE ent') (λe. SOME (mkFun p e)))))
            (OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [t; arrowt] [CaseT; OfT]))
               (OPTION_BIND (ptree_Expr nE ept) (λe. OPTION_BIND (ptree_PEs ent') (λpes. SOME (Mat e pes)))))
        | [t; ept; arrowt; ent'; elset] => NONE
        | [t; ept; arrowt; ent'; elset; ee] =>
          OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [t; arrowt; elset] [IfT; ThenT; ElseT]))
            (OPTION_BIND (ptree_Expr nE ept)
               (λa1. OPTION_BIND (ptree_Expr nE ent') (λa2. OPTION_BIND (ptree_Expr nE ee) (λa3. SOME (If a1 a2 a3)))))
        | t::ept::arrowt::ent'::elset::ee::v26::v27 => NONE)) (λe. SOME (bind_loc e (to_locs l)))
-/
theorem ptree_Expr_pevaled :
  (ptree_Expr nEbase (grammar.parsetree.Lf leaf) = none ∧
  ptree_Expr nEbase (grammar.parsetree.Nd (nt, l) args) = Option.bind (option.OPTION_IGNORE_BIND (option.OPTION_GUARD (nt = mkNT nEbase)) (match args with
    | [] => none
    | [lpart] => 
      option.OPTION_CHOICE (option.OPTION_CHOICE (option.OPTION_CHOICE (ptree_Eliteral lpart) (Option.bind (ptree_FQV lpart) (fun s => some (ast.Var s)))) (Option.bind (ptree_ConstructorName lpart) (fun cname => some (ast.exp.Con (some cname) [])))) (ptree_Expr nEtuple lpart)
    | [lpart, pt] => 
      (if tokcheckl [lpart, pt] [tokens.token.LparT, tokens.token.RparT] then
        some (ast.exp.Con none [])
      else
        if tokcheckl [lpart, pt] [tokens.token.LbrackT, tokens.token.RbrackT] then
          some (ast.exp.Con (some («namespace».id.Short (mlstring.ofString "[]"))) [])
        else
          option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheck lpart tokens.token.OpT)) (ptree_OpID pt))
    | [lpart, pt, rpart] => 
      (if tokcheck lpart tokens.token.LparT then
        option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheck rpart tokens.token.RparT)) (Option.bind (ptree_Eseq pt) (fun eseq => Eseq_encode eseq))
      else
        option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheckl [lpart, rpart] [tokens.token.LbrackT, tokens.token.RbrackT])) (Option.bind (ptree_Exprlist nElist1 pt) (fun elist => some (List.foldr (fun e acc => ast.exp.Con (some («namespace».id.Short (mlstring.ofString "::"))) [e, acc]) (ast.exp.Con (some («namespace».id.Short (mlstring.ofString "[]"))) []) elist))))
    | [lpart, pt, rpart, ept] => none
    | [lpart, pt, rpart, ept, endt] => 
      option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheckl [lpart, rpart, endt] [tokens.token.LetT, tokens.token.InT, tokens.token.EndT])) (Option.bind (ptree_LetDecs pt) (fun letdecs => Option.bind (ptree_Eseq ept) (fun eseq => Option.bind (Eseq_encode eseq) (fun e => some (List.foldr let_dec_exp e letdecs)))))
    | lpart :: pt :: rpart :: ept :: endt :: v22 :: v23 => none)) (fun e => some (bind_loc e (to_locs l)))) ∧
  (ptree_Expr nEtuple (grammar.parsetree.Lf leaf) = none ∧
  ptree_Expr nEtuple (grammar.parsetree.Nd (nt, l) args) = Option.bind (option.OPTION_IGNORE_BIND (option.OPTION_GUARD (nt = mkNT nEtuple)) (match args with
    | [] => none
    | [lpart] => none
    | [lpart, el2] => none
    | [lpart, el2, rpart] => 
      option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheckl [lpart, rpart] [tokens.token.LparT, tokens.token.RparT])) (Option.bind (ptree_Exprlist nElist2 el2) (fun es => some (ast.exp.Con none es)))
    | lpart :: el2 :: rpart :: v14 :: v15 => none)) (fun e => some (bind_loc e (to_locs l)))) ∧
  (ptree_Expr nElist2 (grammar.parsetree.Lf leaf) = none ∧
  ptree_Expr nElist2 (grammar.parsetree.Nd (nt, l) args) = Option.bind (option.OPTION_IGNORE_BIND (option.OPTION_GUARD (nt = mkNT nElist2)) none) (fun e => some (bind_loc e (to_locs l)))) ∧
  (ptree_Expr nElist1 (grammar.parsetree.Lf leaf) = none ∧
  ptree_Expr nElist1 (grammar.parsetree.Nd (nt, l) args) = Option.bind (option.OPTION_IGNORE_BIND (option.OPTION_GUARD (nt = mkNT nElist1)) none) (fun e => some (bind_loc e (to_locs l)))) ∧
  (ptree_Expr nEapp (grammar.parsetree.Lf leaf) = none ∧
  ptree_Expr nEapp (grammar.parsetree.Nd (nt, l) args) = Option.bind (option.OPTION_IGNORE_BIND (option.OPTION_GUARD (nt = mkNT nEapp)) (match args with
    | [] => none
    | [t1] => ptree_Expr nEbase t1
    | [t1, t2] => 
      Option.bind (ptree_Expr nEapp t1) (fun a1 => Option.bind (ptree_Expr nEbase t2) (fun a2 => some (mkAst_App a1 a2)))
    | t1 :: t2 :: v10 :: v11 => none)) (fun e => some (bind_loc e (to_locs l)))) ∧
  (ptree_Expr nEmult (grammar.parsetree.Lf leaf) = none ∧
  ptree_Expr nEmult (grammar.parsetree.Nd (nt, l) args) = Option.bind (option.OPTION_IGNORE_BIND (option.OPTION_GUARD (nt = mkNT nEmult)) (match args with
    | [] => none
    | [t1] => ptree_Expr nEapp t1
    | [t1, opt] => none
    | [t1, opt, t2] => 
      Option.bind (ptree_Expr nEmult t1) (fun a1 => Option.bind (ptree_Op opt) (fun a_op => Option.bind (ptree_Expr nEapp t2) (fun a2 => some (mk_binop a_op a1 a2))))
    | t1 :: opt :: t2 :: v14 :: v15 => none)) (fun e => some (bind_loc e (to_locs l)))) ∧
  (ptree_Expr nEadd (grammar.parsetree.Lf leaf) = none ∧
  ptree_Expr nEadd (grammar.parsetree.Nd (nt, l) args) = Option.bind (option.OPTION_IGNORE_BIND (option.OPTION_GUARD (nt = mkNT nEadd)) (match args with
    | [] => none
    | [t1] => ptree_Expr nEmult t1
    | [t1, opt] => none
    | [t1, opt, t2] => 
      Option.bind (ptree_Expr nEadd t1) (fun a1 => Option.bind (ptree_Op opt) (fun a_op => Option.bind (ptree_Expr nEmult t2) (fun a2 => some (mk_binop a_op a1 a2))))
    | t1 :: opt :: t2 :: v14 :: v15 => none)) (fun e => some (bind_loc e (to_locs l)))) ∧
  (ptree_Expr nElistop (grammar.parsetree.Lf leaf) = none ∧
  ptree_Expr nElistop (grammar.parsetree.Nd (nt, l) args) = Option.bind (option.OPTION_IGNORE_BIND (option.OPTION_GUARD (nt = mkNT nElistop)) (match args with
    | [] => none
    | [t1] => ptree_Expr nEadd t1
    | [t1, opt] => none
    | [t1, opt, t2] => 
      Option.bind (ptree_Expr nEadd t1) (fun a1 => Option.bind (ptree_Op opt) (fun a_op => Option.bind (ptree_Expr nElistop t2) (fun a2 => some (mk_binop a_op a1 a2))))
    | t1 :: opt :: t2 :: v14 :: v15 => none)) (fun e => some (bind_loc e (to_locs l)))) ∧
  (ptree_Expr nErel (grammar.parsetree.Lf leaf) = none ∧
  ptree_Expr nErel (grammar.parsetree.Nd (nt, l) args) = Option.bind (option.OPTION_IGNORE_BIND (option.OPTION_GUARD (nt = mkNT nErel)) (match args with
    | [] => none
    | [t1] => ptree_Expr nElistop t1
    | [t1, opt] => none
    | [t1, opt, t2] => 
      Option.bind (ptree_Expr nErel t1) (fun a1 => Option.bind (ptree_Op opt) (fun a_op => Option.bind (ptree_Expr nElistop t2) (fun a2 => some (mk_binop a_op a1 a2))))
    | t1 :: opt :: t2 :: v14 :: v15 => none)) (fun e => some (bind_loc e (to_locs l)))) ∧
  (ptree_Expr nEcomp (grammar.parsetree.Lf leaf) = none ∧
  ptree_Expr nEcomp (grammar.parsetree.Nd (nt, l) args) = Option.bind (option.OPTION_IGNORE_BIND (option.OPTION_GUARD (nt = mkNT nEcomp)) (match args with
    | [] => none
    | [t1] => ptree_Expr nErel t1
    | [t1, opt] => none
    | [t1, opt, t2] => 
      Option.bind (ptree_Expr nEcomp t1) (fun a1 => Option.bind (ptree_Op opt) (fun a_op => Option.bind (ptree_Expr nErel t2) (fun a2 => some (mk_binop a_op a1 a2))))
    | t1 :: opt :: t2 :: v14 :: v15 => none)) (fun e => some (bind_loc e (to_locs l)))) ∧
  (ptree_Expr nEbefore (grammar.parsetree.Lf leaf) = none ∧
  ptree_Expr nEbefore (grammar.parsetree.Nd (nt, l) args) = Option.bind (option.OPTION_IGNORE_BIND (option.OPTION_GUARD (nt = mkNT nEbefore)) (match args with
    | [] => none
    | [t1] => ptree_Expr nEcomp t1
    | [t1, opt] => none
    | [t1, opt, t2] => 
      option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheck opt (tokens.token.AlphaT (mlstring.ofString "before")))) (Option.bind (ptree_Expr nEbefore t1) (fun a1 => Option.bind (ptree_Expr nEcomp t2) (fun a2 => some (mk_binop («namespace».id.Short (mlstring.ofString "before")) a1 a2))))
    | t1 :: opt :: t2 :: v14 :: v15 => none)) (fun e => some (bind_loc e (to_locs l)))) ∧
  (ptree_Expr nEtyped (grammar.parsetree.Lf leaf) = none ∧
  ptree_Expr nEtyped (grammar.parsetree.Nd (nt, l) args) = Option.bind (option.OPTION_IGNORE_BIND (option.OPTION_GUARD (nt = mkNT nEtyped)) (match args with
    | [] => none
    | [e_pt] => ptree_Expr nEbefore e_pt
    | [e_pt, colon] => none
    | [e_pt, colon, ty_pt] => 
      option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheck colon tokens.token.ColonT)) (Option.bind (ptree_Expr nEbefore e_pt) (fun e => Option.bind (ptree_Type nType ty_pt) (fun ty => some (ast.exp.Tannot e ty))))
    | e_pt :: colon :: ty_pt :: v14 :: v15 => none)) (fun e => some (bind_loc e (to_locs l)))) ∧
  (ptree_Expr nElogicAND (grammar.parsetree.Lf leaf) = none ∧
  ptree_Expr nElogicAND (grammar.parsetree.Nd (nt, l) args) = Option.bind (option.OPTION_IGNORE_BIND (option.OPTION_GUARD (nt = mkNT nElogicAND)) (match args with
    | [] => none
    | [t1] => ptree_Expr nEtyped t1
    | [t1, andt] => none
    | [t1, andt, t2] => 
      option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheck andt tokens.token.AndalsoT)) (Option.bind (ptree_Expr nElogicAND t1) (fun a1 => Option.bind (ptree_Expr nEtyped t2) (fun a2 => some (ast.exp.Log ast.lop.Andalso a1 a2))))
    | t1 :: andt :: t2 :: v14 :: v15 => none)) (fun e => some (bind_loc e (to_locs l)))) ∧
  (ptree_Expr nElogicOR (grammar.parsetree.Lf leaf) = none ∧
  ptree_Expr nElogicOR (grammar.parsetree.Nd (nt, l) args) = Option.bind (option.OPTION_IGNORE_BIND (option.OPTION_GUARD (nt = mkNT nElogicOR)) (match args with
    | [] => none
    | [t1] => ptree_Expr nElogicAND t1
    | [t1, ort] => none
    | [t1, ort, t2] => 
      option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheck ort tokens.token.OrelseT)) (Option.bind (ptree_Expr nElogicOR t1) (fun a1 => Option.bind (ptree_Expr nElogicAND t2) (fun a2 => some (ast.exp.Log ast.lop.Orelse a1 a2))))
    | t1 :: ort :: t2 :: v14 :: v15 => none)) (fun e => some (bind_loc e (to_locs l)))) ∧
  (ptree_Expr nEhandle (grammar.parsetree.Lf leaf) = none ∧
  ptree_Expr nEhandle (grammar.parsetree.Nd (nt, l) args) = Option.bind (option.OPTION_IGNORE_BIND (option.OPTION_GUARD (nt = mkNT nEhandle)) (match args with
    | [] => none
    | [pt] => ptree_Expr nElogicOR pt
    | [pt, handlet] => none
    | [pt, handlet, ent'] => 
      option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheck handlet tokens.token.HandleT)) (Option.bind (ptree_Expr nElogicOR pt) (fun e => Option.bind (ptree_PEs ent') (fun pes => some (ast.exp.Handle e pes))))
    | pt :: handlet :: ent' :: v14 :: v15 => none)) (fun e => some (bind_loc e (to_locs l)))) ∧
  ptree_Expr nE (grammar.parsetree.Lf leaf) = none ∧
  ptree_Expr nE (grammar.parsetree.Nd (nt, l) args) = Option.bind (option.OPTION_IGNORE_BIND (option.OPTION_GUARD (nt = mkNT nE)) (match args with
    | [] => none
    | [t] => ptree_Expr nEhandle t
    | [t, ept] => 
      option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheck t tokens.token.RaiseT)) (Option.bind (ptree_Expr nE ept) (fun e => some (ast.exp.Raise e)))
    | [t, ept, arrowt] => none
    | [t, ept, arrowt, ent'] => 
      option.OPTION_CHOICE (option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheckl [t, arrowt] [tokens.token.FnT, tokens.token.DarrowT])) (Option.bind (ptree_Pattern nPattern ept) (fun p => Option.bind (ptree_Expr nE ent') (fun e => some (mkFun p e))))) (option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheckl [t, arrowt] [tokens.token.CaseT, tokens.token.OfT])) (Option.bind (ptree_Expr nE ept) (fun e => Option.bind (ptree_PEs ent') (fun pes => some (ast.exp.Mat e pes)))))
    | [t, ept, arrowt, ent', elset] => none
    | [t, ept, arrowt, ent', elset, ee] => 
      option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheckl [t, arrowt, elset] [tokens.token.IfT, tokens.token.ThenT, tokens.token.ElseT])) (Option.bind (ptree_Expr nE ept) (fun a1 => Option.bind (ptree_Expr nE ent') (fun a2 => Option.bind (ptree_Expr nE ee) (fun a3 => some (ast.exp.If a1 a2 a3)))))
    | t :: ept :: arrowt :: ent' :: elset :: ee :: v26 :: v27 => none)) (fun e => some (bind_loc e (to_locs l))) := by sorry

/- HOL4:
(∀nm ast.
     ptree_Exprlist nm ast =
     case ast of
       Lf v => NONE
     | Nd (mkNT nElist1,v5) [] => NONE
     | Nd (mkNT nElist1,v5) [sing] => OPTION_BIND (ptree_Expr nE sing) (λe. SOME [e])
     | Nd (mkNT nElist1,v5) [sing; ct] => NONE
     | Nd (mkNT nElist1,v5) [sing; ct; el1] =>
       OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck ct CommaT))
         (OPTION_BIND (ptree_Expr nE sing)
            (λfront. OPTION_BIND (ptree_Exprlist nElist1 el1) (λback. SOME (front::back))))
     | Nd (mkNT nElist1,v5) (sing::ct::el1::v14::v15) => NONE
     | Nd (mkNT nElist2,v5) [] => NONE
     | Nd (mkNT nElist2,v5) [e] => NONE
     | Nd (mkNT nElist2,v5) [e; ct] => NONE
     | Nd (mkNT nElist2,v5) [e; ct; el1] =>
       OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck ct CommaT))
         (OPTION_BIND (ptree_Expr nE e) (λfront. OPTION_BIND (ptree_Exprlist nElist1 el1) (λback. SOME (front::back))))
     | Nd (mkNT nElist2,v5) (e::ct::el1::v14::v15) => NONE
     | Nd (nt,v5) subs => NONE) ∧
  (∀ast.
     ptree_AndFDecls ast =
     case ast of
       Lf v => NONE
     | Nd (mkNT nAndFDecls,v5) [] => NONE
     | Nd (mkNT nAndFDecls,v5) [single] => OPTION_BIND (ptree_FDecl single) (λfdec. SOME [fdec])
     | Nd (mkNT nAndFDecls,v5) [single; andt] => NONE
     | Nd (mkNT nAndFDecls,v5) [single; andt; fdecpt] =>
       OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck andt AndT))
         (OPTION_BIND (ptree_AndFDecls single)
            (λfdecs. OPTION_BIND (ptree_FDecl fdecpt) (λfdec. SOME (fdecs ++ [fdec]))))
     | Nd (mkNT nAndFDecls,v5) (single::andt::fdecpt::v14::v15) => NONE
     | Nd (nt,v5) subs => NONE) ∧
  (∀ast.
     ptree_FDecl ast =
     case ast of
       Lf v => NONE
     | Nd (mkNT nFDecl,v5) [] => NONE
     | Nd (mkNT nFDecl,v5) [fname_pt] => NONE
     | Nd (mkNT nFDecl,v5) [fname_pt; pats_pt] => NONE
     | Nd (mkNT nFDecl,v5) [fname_pt; pats_pt; eqt] => NONE
     | Nd (mkNT nFDecl,v5) [fname_pt; pats_pt; eqt; body_pt] =>
       OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck eqt EqualsT))
         (OPTION_BIND (ptree_V fname_pt)
            (λfname.
               OPTION_BIND (ptree_PbaseList1 pats_pt)
                 (λps.
                    OPTION_BIND (oHD ps)
                      (λp1.
                         OPTION_BIND (ptree_Expr nE body_pt) (λbody0. SOME (fname,dePat p1 (FOLDR mkFun body0 (TL ps))))))))
     | Nd (mkNT nFDecl,v5) [fname_pt; pats_pt; eqt; body_pt; eqt'] => NONE
     | Nd (mkNT nFDecl,v5) [fname_pt; pats_pt; eqt; body_pt; eqt'; body_pt'] =>
       OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [eqt; eqt'] [ColonT; EqualsT]))
         (OPTION_BIND (ptree_V fname_pt)
            (λfname.
               OPTION_BIND (ptree_PbaseList1 pats_pt)
                 (λps.
                    OPTION_BIND (oHD ps)
                      (λp1.
                         OPTION_BIND (ptree_Expr nE body_pt')
                           (λbody0.
                              OPTION_BIND (ptree_Type nType body_pt)
                                (λty. SOME (fname,dePat p1 (FOLDR mkFun (Tannot body0 ty) (TL ps)))))))))
     | Nd (mkNT nFDecl,v5) (fname_pt::pats_pt::eqt::body_pt::eqt'::body_pt'::v26::v27) => NONE
     | Nd (nt,v5) subs => NONE) ∧
  (∀ptree.
     ptree_LetDecs ptree =
     case ptree of
       Lf v => NONE
     | Nd (nt,v5) args =>
       if nt ≠ mkNT nLetDecs then NONE
       else
         case args of
           [] => SOME []
         | [ld_pt] => NONE
         | [ld_pt; lds_pt] =>
           if tokcheck ld_pt SemicolonT then ptree_LetDecs lds_pt
           else OPTION_BIND (ptree_LetDec ld_pt) (λld. OPTION_BIND (ptree_LetDecs lds_pt) (λlds. SOME (ld::lds)))
         | ld_pt::lds_pt::v10::v11 => NONE) ∧
  (∀ptree.
     ptree_LetDec ptree =
     case ptree of
       Lf v => NONE
     | Nd (nt,locs) args =>
       if nt ≠ mkNT nLetDec then NONE
       else
         case args of
           [] => NONE
         | [funtok] => NONE
         | [funtok; andfdecls_pt] =>
           OPTION_CHOICE
             (OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck funtok FunT))
                (OPTION_BIND (ptree_AndFDecls andfdecls_pt) (λfds. SOME (LetFun fds))))
             (OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck funtok OpenT))
                (OPTION_BIND (ptree_ModPath andfdecls_pt) (λpath. SOME (LetOpen (to_locs locs) path))))
         | [funtok; andfdecls_pt; eqtok] => NONE
         | [funtok; andfdecls_pt; eqtok; e_pt] =>
           OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [funtok; eqtok] [ValT; EqualsT]))
             (OPTION_BIND (ptree_Pattern nPattern andfdecls_pt)
                (λp. OPTION_BIND (ptree_Expr nE e_pt) (λe. SOME (LetVal p e))))
         | funtok::andfdecls_pt::eqtok::e_pt::v18::v19 => NONE) ∧ (∀v1. ptree_PEs (Lf v1) = NONE) ∧
  (∀v2 nt args.
     ptree_PEs (Nd (nt,v2) args) =
     if nt ≠ mkNT nPEs then NONE
     else
       case args of
         [] => NONE
       | [pattern_pt] => NONE
       | [pattern_pt; arrow_pt] => NONE
       | [pattern_pt; arrow_pt; pe_pt] =>
         OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck arrow_pt DarrowT))
           (OPTION_BIND (ptree_Pattern nPattern pattern_pt)
              (λpat. OPTION_BIND (ptree_PE pe_pt) (λ(e,pes). SOME ((pat,e)::pes))))
       | pattern_pt::arrow_pt::pe_pt::v14::v15 => NONE) ∧ (∀v3. ptree_PE (Lf v3) = NONE) ∧
  (∀v4 nt args.
     ptree_PE (Nd (nt,v4) args) =
     if nt ≠ mkNT nPE then NONE
     else
       case args of
         [] => NONE
       | [eorraise_pt] => NONE
       | [eorraise_pt; pesfx_pt] =>
         OPTION_CHOICE
           (OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck eorraise_pt RaiseT))
              (OPTION_BIND (ptree_PE pesfx_pt) (λ(e,pes). SOME (Raise e,pes))))
           (OPTION_BIND (ptree_Expr nElogicOR eorraise_pt)
              (λe.
                 OPTION_BIND (ptree_PEsfx pesfx_pt)
                   (λ(handlep,pes). SOME (if handlep then (Handle e pes,[]) else (e,pes)))))
       | [eorraise_pt; pesfx_pt; arrowof_tok] => NONE
       | [eorraise_pt; pesfx_pt; arrowof_tok; last_pt] =>
         OPTION_CHOICE
           (OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [eorraise_pt; arrowof_tok] [FnT; DarrowT]))
              (OPTION_BIND (ptree_Pattern nPattern pesfx_pt)
                 (λpat. OPTION_BIND (ptree_Expr nE last_pt) (λe. SOME (mkFun pat e,[])))))
           (OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [eorraise_pt; arrowof_tok] [CaseT; OfT]))
              (OPTION_BIND (ptree_Expr nE pesfx_pt) (λe. OPTION_BIND (ptree_PEs last_pt) (λpes. SOME (Mat e pes,[])))))
       | [eorraise_pt; pesfx_pt; arrowof_tok; last_pt; elsetok] => NONE
       | [eorraise_pt; pesfx_pt; arrowof_tok; last_pt; elsetok; else_pt] =>
         OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [eorraise_pt; arrowof_tok; elsetok] [IfT; ThenT; ElseT]))
           (OPTION_BIND (ptree_Expr nE pesfx_pt)
              (λge.
                 OPTION_BIND (ptree_Expr nE last_pt)
                   (λte. OPTION_BIND (ptree_PE else_pt) (λ(ee,rest). SOME (If ge te ee,rest)))))
       | eorraise_pt::pesfx_pt::arrowof_tok::last_pt::elsetok::else_pt::v26::v27 => NONE) ∧
  (∀v5. ptree_PEsfx (Lf v5) = NONE) ∧
  (∀v6 nt args.
     ptree_PEsfx (Nd (nt,v6) args) =
     if nt ≠ mkNT nPEsfx then NONE
     else
       case args of
         [] => SOME (F,[])
       | [handlebar_tok] => NONE
       | [handlebar_tok; pes_pt] =>
         OPTION_CHOICE
           (OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck handlebar_tok HandleT))
              (OPTION_BIND (ptree_PEs pes_pt) (λpes. SOME (T,pes))))
           (OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck handlebar_tok BarT))
              (OPTION_BIND (ptree_PEs pes_pt) (λpes. SOME (F,pes))))
       | handlebar_tok::pes_pt::v10::v11 => NONE) ∧ (∀v7. ptree_Eseq (Lf v7) = NONE) ∧
  ∀v8 nt args.
    ptree_Eseq (Nd (nt,v8) args) =
    if nt ≠ mkNT nEseq then NONE
    else
      case args of
        [] => NONE
      | [single] => OPTION_BIND (ptree_Expr nE single) (λe. SOME [e])
      | [single; semi] => NONE
      | [single; semi; seq_pt] =>
        OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck semi SemicolonT))
          (OPTION_BIND (ptree_Expr nE single) (λe. OPTION_BIND (ptree_Eseq seq_pt) (λseq. SOME (e::seq))))
      | single::semi::seq_pt::v14::v15 => NONE
-/
theorem ptree_Expr_others :
  (∀ nm ast, ptree_Exprlist nm ast = (match ast with
    | grammar.parsetree.Lf v => none
    | grammar.parsetree.Nd (Sum.inl nElist1, v5) [] => none
    | grammar.parsetree.Nd (Sum.inl nElist1, v5) [sing] => Option.bind (ptree_Expr nE sing) (fun e => some [e])
    | grammar.parsetree.Nd (Sum.inl nElist1, v5) [sing, ct] => none
    | grammar.parsetree.Nd (Sum.inl nElist1, v5) [sing, ct, el1] => 
      option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheck ct tokens.token.CommaT)) (Option.bind (ptree_Expr nE sing) (fun front => Option.bind (ptree_Exprlist nElist1 el1) (fun back => some (front :: back))))
    | grammar.parsetree.Nd (Sum.inl nElist1, v5) (sing :: ct :: el1 :: v14 :: v15) => none
    | grammar.parsetree.Nd (Sum.inl nElist2, v5) [] => none
    | grammar.parsetree.Nd (Sum.inl nElist2, v5) [e] => none
    | grammar.parsetree.Nd (Sum.inl nElist2, v5) [e, ct] => none
    | grammar.parsetree.Nd (Sum.inl nElist2, v5) [e, ct, el1] => 
      option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheck ct tokens.token.CommaT)) (Option.bind (ptree_Expr nE e) (fun front => Option.bind (ptree_Exprlist nElist1 el1) (fun back => some (front :: back))))
    | grammar.parsetree.Nd (Sum.inl nElist2, v5) (e :: ct :: el1 :: v14 :: v15) => none
    | grammar.parsetree.Nd (nt, v5) subs => none)) ∧
  (∀ ast, ptree_AndFDecls ast = (match ast with
    | grammar.parsetree.Lf v => none
    | grammar.parsetree.Nd (Sum.inl nAndFDecls, v5) [] => none
    | grammar.parsetree.Nd (Sum.inl nAndFDecls, v5) [single] => Option.bind (ptree_FDecl single) (fun fdec => some [fdec])
    | grammar.parsetree.Nd (Sum.inl nAndFDecls, v5) [single, andt] => none
    | grammar.parsetree.Nd (Sum.inl nAndFDecls, v5) [single, andt, fdecpt] => 
      option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheck andt tokens.token.AndT)) (Option.bind (ptree_AndFDecls single) (fun fdecs => Option.bind (ptree_FDecl fdecpt) (fun fdec => some (fdecs ++ [fdec]))))
    | grammar.parsetree.Nd (Sum.inl nAndFDecls, v5) (single :: andt :: fdecpt :: v14 :: v15) => none
    | grammar.parsetree.Nd (nt, v5) subs => none)) ∧
  (∀ ast, ptree_FDecl ast = (match ast with
    | grammar.parsetree.Lf v => none
    | grammar.parsetree.Nd (Sum.inl nFDecl, v5) [] => none
    | grammar.parsetree.Nd (Sum.inl nFDecl, v5) [fname_pt] => none
    | grammar.parsetree.Nd (Sum.inl nFDecl, v5) [fname_pt, pats_pt] => none
    | grammar.parsetree.Nd (Sum.inl nFDecl, v5) [fname_pt, pats_pt, eqt] => none
    | grammar.parsetree.Nd (Sum.inl nFDecl, v5) [fname_pt, pats_pt, eqt, body_pt] => 
      option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheck eqt tokens.token.EqualsT)) (Option.bind (ptree_V fname_pt) (fun fname => Option.bind (ptree_PbaseList1 pats_pt) (fun ps => Option.bind (List.head? ps) (fun p1 => Option.bind (ptree_Expr nE body_pt) (fun body0 => some (fname, dePat p1 (List.foldr mkFun body0 (List.tail ps))))))))
    | grammar.parsetree.Nd (Sum.inl nFDecl, v5) [fname_pt, pats_pt, eqt, body_pt, eqt'] => none
    | grammar.parsetree.Nd (Sum.inl nFDecl, v5) [fname_pt, pats_pt, eqt, body_pt, eqt', body_pt'] => 
      option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheckl [eqt, eqt'] [tokens.token.ColonT, tokens.token.EqualsT])) (Option.bind (ptree_V fname_pt) (fun fname => Option.bind (ptree_PbaseList1 pats_pt) (fun ps => Option.bind (List.head? ps) (fun p1 => Option.bind (ptree_Expr nE body_pt') (fun body0 => Option.bind (ptree_Type nType body_pt) (fun ty => some (fname, dePat p1 (List.foldr mkFun (_root_.ast.exp.Tannot body0 ty) (List.tail ps)))))))))
    | grammar.parsetree.Nd (Sum.inl nFDecl, v5) (fname_pt :: pats_pt :: eqt :: body_pt :: eqt' :: body_pt' :: v26 :: v27) => none
    | grammar.parsetree.Nd (nt, v5) subs => none)) ∧
  (∀ ptree, ptree_LetDecs ptree = (match ptree with
    | grammar.parsetree.Lf v => none
    | grammar.parsetree.Nd (nt, v5) args => 
      (if nt ≠ mkNT nLetDecs then
        none
      else
        (match args with
          | [] => some []
          | [ld_pt] => none
          | [ld_pt, lds_pt] => 
            (if tokcheck ld_pt tokens.token.SemicolonT then
              ptree_LetDecs lds_pt
            else
              Option.bind (ptree_LetDec ld_pt) (fun ld => Option.bind (ptree_LetDecs lds_pt) (fun lds => some (ld :: lds))))
          | ld_pt :: lds_pt :: v10 :: v11 => none)))) ∧
  (∀ ptree, ptree_LetDec ptree = (match ptree with
    | grammar.parsetree.Lf v => none
    | grammar.parsetree.Nd (nt, locs) args => 
      (if nt ≠ mkNT nLetDec then
        none
      else
        (match args with
          | [] => none
          | [funtok] => none
          | [funtok, andfdecls_pt] => 
            option.OPTION_CHOICE (option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheck funtok tokens.token.FunT)) (Option.bind (ptree_AndFDecls andfdecls_pt) (fun fds => some (let_dec.LetFun fds)))) (option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheck funtok tokens.token.OpenT)) (Option.bind (ptree_ModPath andfdecls_pt) (fun path => some (let_dec.LetOpen (to_locs locs) path))))
          | [funtok, andfdecls_pt, eqtok] => none
          | [funtok, andfdecls_pt, eqtok, e_pt] => 
            option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheckl [funtok, eqtok] [tokens.token.ValT, tokens.token.EqualsT])) (Option.bind (ptree_Pattern nPattern andfdecls_pt) (fun p => Option.bind (ptree_Expr nE e_pt) (fun e => some (let_dec.LetVal p e))))
          | funtok :: andfdecls_pt :: eqtok :: e_pt :: v18 :: v19 => none)))) ∧
  (∀ v1, ptree_PEs (grammar.parsetree.Lf v1) = none) ∧
  (∀ v2 nt args, ptree_PEs (grammar.parsetree.Nd (nt, v2) args) = (if nt ≠ mkNT nPEs then
    none
  else
    (match args with
      | [] => none
      | [pattern_pt] => none
      | [pattern_pt, arrow_pt] => none
      | [pattern_pt, arrow_pt, pe_pt] => 
        option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheck arrow_pt tokens.token.DarrowT)) (Option.bind (ptree_Pattern nPattern pattern_pt) (fun pat => Option.bind (ptree_PE pe_pt) (fun | (e, pes) => some ((pat, e) :: pes))))
      | pattern_pt :: arrow_pt :: pe_pt :: v14 :: v15 => none))) ∧
  (∀ v3, ptree_PE (grammar.parsetree.Lf v3) = none) ∧
  (∀ v4 nt args, ptree_PE (grammar.parsetree.Nd (nt, v4) args) = (if nt ≠ mkNT nPE then
    none
  else
    (match args with
      | [] => none
      | [eorraise_pt] => none
      | [eorraise_pt, pesfx_pt] => 
        option.OPTION_CHOICE (option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheck eorraise_pt tokens.token.RaiseT)) (Option.bind (ptree_PE pesfx_pt) (fun | (e, pes) => some (_root_.ast.exp.Raise e, pes)))) (Option.bind (ptree_Expr nElogicOR eorraise_pt) (fun e => Option.bind (ptree_PEsfx pesfx_pt) (fun | (handlep, pes) => some (if handlep then (_root_.ast.exp.Handle e pes, []) else (e, pes)))))
      | [eorraise_pt, pesfx_pt, arrowof_tok] => none
      | [eorraise_pt, pesfx_pt, arrowof_tok, last_pt] => 
        option.OPTION_CHOICE (option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheckl [eorraise_pt, arrowof_tok] [tokens.token.FnT, tokens.token.DarrowT])) (Option.bind (ptree_Pattern nPattern pesfx_pt) (fun pat => Option.bind (ptree_Expr nE last_pt) (fun e => some (mkFun pat e, []))))) (option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheckl [eorraise_pt, arrowof_tok] [tokens.token.CaseT, tokens.token.OfT])) (Option.bind (ptree_Expr nE pesfx_pt) (fun e => Option.bind (ptree_PEs last_pt) (fun pes => some (_root_.ast.exp.Mat e pes, [])))))
      | [eorraise_pt, pesfx_pt, arrowof_tok, last_pt, elsetok] => none
      | [eorraise_pt, pesfx_pt, arrowof_tok, last_pt, elsetok, else_pt] => 
        option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheckl [eorraise_pt, arrowof_tok, elsetok] [tokens.token.IfT, tokens.token.ThenT, tokens.token.ElseT])) (Option.bind (ptree_Expr nE pesfx_pt) (fun ge => Option.bind (ptree_Expr nE last_pt) (fun te => Option.bind (ptree_PE else_pt) (fun | (ee, rest) => some (_root_.ast.exp.If ge te ee, rest)))))
      | eorraise_pt :: pesfx_pt :: arrowof_tok :: last_pt :: elsetok :: else_pt :: v26 :: v27 => none))) ∧
  (∀ v5, ptree_PEsfx (grammar.parsetree.Lf v5) = none) ∧
  (∀ v6 nt args, ptree_PEsfx (grammar.parsetree.Nd (nt, v6) args) = (if nt ≠ mkNT nPEsfx then
    none
  else
    (match args with
      | [] => some (false, [])
      | [handlebar_tok] => none
      | [handlebar_tok, pes_pt] => 
        option.OPTION_CHOICE (option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheck handlebar_tok tokens.token.HandleT)) (Option.bind (ptree_PEs pes_pt) (fun pes => some (true, pes)))) (option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheck handlebar_tok tokens.token.BarT)) (Option.bind (ptree_PEs pes_pt) (fun pes => some (false, pes))))
      | handlebar_tok :: pes_pt :: v10 :: v11 => none))) ∧
  (∀ v7, ptree_Eseq (grammar.parsetree.Lf v7) = none) ∧
  (∀ v8 nt args, ptree_Eseq (grammar.parsetree.Nd (nt, v8) args) = (if nt ≠ mkNT nEseq then
    none
  else
    (match args with
      | [] => none
      | [single] => Option.bind (ptree_Expr nE single) (fun e => some [e])
      | [single, semi] => none
      | [single, semi, seq_pt] => 
        option.OPTION_IGNORE_BIND (option.OPTION_GUARD (tokcheck semi tokens.token.SemicolonT)) (Option.bind (ptree_Expr nE single) (fun e => Option.bind (ptree_Eseq seq_pt) (fun seq => some (e :: seq))))
      | single :: semi :: seq_pt :: v14 :: v15 => none))) := by sorry

/- HOL4:
  ptree_StructName pt = SOME mn ⇒
  ptree_ModPath (Nd (mkNT nModPath,loc) [pt]) = SOME [mn]
-/
theorem ptree_ModPath_StructName :
  ptree_StructName pt = some mn → ptree_ModPath (grammar.parsetree.Nd (mkNT nModPath, loc) [pt]) = some [mn] := by sorry

/- HOL4:
  ptree_ModPath (Nd (mkNT nModPath,loc) [Lf (TOK (LongidT p n),locs)]) =
    SOME (path_to_mods p ++ [n])
-/
theorem ptree_ModPath_LongidT {locs : location.locs} :
  ptree_ModPath (grammar.parsetree.Nd (mkNT nModPath, loc) [grammar.parsetree.Lf (grammar.symbol.TOK (tokens.token.LongidT p n), locs)]) = some (path_to_mods p ++ [n]) := by sorry

/- HOL4:
  ptree_ModPath pt = SOME path ⇒ path ≠ []
-/
theorem ptree_ModPath_nonempty {path : List modN} :
  ptree_ModPath pt = some path → path ≠ [] := by sorry

end cmlPtreeConversion
