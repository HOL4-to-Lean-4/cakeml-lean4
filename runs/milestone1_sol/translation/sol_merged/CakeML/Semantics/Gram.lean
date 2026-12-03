import CakeML.Semantics.LexerFun
import CakeML.Prelude.Grammar

namespace gram

open tokens (token path)
open string

/- HOL4: Definition validMultSym_def:
  validMultSym s ⇔ "/" ≼ s ∨ "*" ≼ s ∨ "%" ≼ s ∨ "&" ≼ s -/
def validMultSym (s : string) : Prop := ∃ c ∈ [47, 42, 37, 38], s.head? = some c

/- HOL4: Definition validAddSym_def:
  validAddSym s ⇔ s ≠ "" ∧ HD s ∈ {#"+"; #"-"; #"\094" (* caret *)} ∨
                  2 ≤ LENGTH s ∧ HD s = #"|" -/
def validAddSym (s : string) : Prop :=
  (∃ c ∈ [43, 45, 94], s.head? = some c) ∨ (2 ≤ s.length ∧ s.head? = some 124)

/- HOL4: Definition validRelSym_def:
  validRelSym s ⇔ "<" ≼ s ∨ ">" ≼ s ∨ (2 ≤ LENGTH s ∧ ("=" ≼ s ∨ "~" ≼ s)) -/
def validRelSym (s : string) : Prop :=
  s.head? = some 60 ∨ s.head? = some 62 ∨ (2 ≤ s.length ∧ (s.head? = some 61 ∨ s.head? = some 126))

/- HOL4: Definition validListSym_def:
  validListSym s ⇔ "@" ≼ s ∨ (":" ≼ s ∧ 2 ≤ LENGTH s ∧ s ≠ ":=") -/
def validListSym (s : string) : Prop :=
  s.head? = some 64 ∨ (s.head? = some 58 ∧ 2 ≤ s.length ∧ s ≠ [58, 61])

/- HOL4: Definition validPrefixSym_def:
  validPrefixSym s ⇔ s = "~" ∨ "!" ≼ s ∨ "?" ≼ s -/
def validPrefixSym (s : string) : Prop := s = [126] ∨ s.head? = some 33 ∨ s.head? = some 63

/- HOL4: Definition validModName_def:
  validModName s ⇔ lexer_fun$get_token (explode s) = AlphaT s -/
def validModName (s : mlstring.mlstring) : Prop := lexer_fun.get_token (mlstring.explode s) = .AlphaT s

/- HOL4: Definition validModPath_def:
  validModPath End = T ∧
  validModPath (Mod s path) = (validModName s ∧ validModPath path) -/
def validModPath : path → Prop
  | .End => True
  | .Mod s p => validModName s ∧ validModPath p

/- HOL4: Definition isLongModidT_def[simp]:
  isLongModidT (LongidT path s) = (validModPath path ∧ validModName s) ∧
  isLongModidT _ = F -/
def isLongModidT : token → Prop
  | .LongidT p s => validModPath p ∧ validModName s
  | _ => False

/- HOL4: MMLnonT is the finite type of cmlG nonterminals, numbered by num2MMLnonT. -/
inductive MMLnonT where
  | nV
  | nUQTyOp
  | nUQConstructorName
  | nTyvarN
  | nTypeName
  | nTypeList2
  | nTypeList1
  | nTypeDec
  | nTypeAbbrevDec
  | nType
  | nTyVarList
  | nTyOp
  | nTopLevelDecs
  | nTbaseList
  | nTbase
  | nStructure
  | nStructName
  | nSpecLineList
  | nSpecLine
  | nSignatureValue
  | nRelOps
  | nPtuple
  | nPcons
  | nPbaseList1
  | nPbase
  | nPatternList
  | nPattern
  | nPas
  | nPapp
  | nPType
  | nPTbase
  | nPEsfx
  | nPEs
  | nPE
  | nPConApp
  | nOptionalSignatureAscription
  | nOptTypEqn
  | nOpID
  | nNonETopLevelDecs
  | nMultOps
  | nModPath
  | nListOps
  | nLetDecs
  | nLetDec
  | nFQV
  | nFDecl
  | nEtyped
  | nEtuple
  | nEseq
  | nErel
  | nEmult
  | nElogicOR
  | nElogicAND
  | nEliteral
  | nElistop
  | nElist2
  | nElist1
  | nEhandle
  | nEcomp
  | nEbefore
  | nEbase
  | nEapp
  | nEadd
  | nE
  | nDtypeDecls
  | nDtypeDecl
  | nDtypeCons
  | nDecls
  | nDecl
  | nDconstructor
  | nDType
  | nConstructorName
  | nCompOps
  | nAndFDecls
  | nAddOps
  deriving DecidableEq, Inhabited

/- HOL4: MMLnonT2num returns the index from the stored enumeration. -/
def MMLnonT2num : MMLnonT → Nat
  | .nV => 0
  | .nUQTyOp => 1
  | .nUQConstructorName => 2
  | .nTyvarN => 3
  | .nTypeName => 4
  | .nTypeList2 => 5
  | .nTypeList1 => 6
  | .nTypeDec => 7
  | .nTypeAbbrevDec => 8
  | .nType => 9
  | .nTyVarList => 10
  | .nTyOp => 11
  | .nTopLevelDecs => 12
  | .nTbaseList => 13
  | .nTbase => 14
  | .nStructure => 15
  | .nStructName => 16
  | .nSpecLineList => 17
  | .nSpecLine => 18
  | .nSignatureValue => 19
  | .nRelOps => 20
  | .nPtuple => 21
  | .nPcons => 22
  | .nPbaseList1 => 23
  | .nPbase => 24
  | .nPatternList => 25
  | .nPattern => 26
  | .nPas => 27
  | .nPapp => 28
  | .nPType => 29
  | .nPTbase => 30
  | .nPEsfx => 31
  | .nPEs => 32
  | .nPE => 33
  | .nPConApp => 34
  | .nOptionalSignatureAscription => 35
  | .nOptTypEqn => 36
  | .nOpID => 37
  | .nNonETopLevelDecs => 38
  | .nMultOps => 39
  | .nModPath => 40
  | .nListOps => 41
  | .nLetDecs => 42
  | .nLetDec => 43
  | .nFQV => 44
  | .nFDecl => 45
  | .nEtyped => 46
  | .nEtuple => 47
  | .nEseq => 48
  | .nErel => 49
  | .nEmult => 50
  | .nElogicOR => 51
  | .nElogicAND => 52
  | .nEliteral => 53
  | .nElistop => 54
  | .nElist2 => 55
  | .nElist1 => 56
  | .nEhandle => 57
  | .nEcomp => 58
  | .nEbefore => 59
  | .nEbase => 60
  | .nEapp => 61
  | .nEadd => 62
  | .nE => 63
  | .nDtypeDecls => 64
  | .nDtypeDecl => 65
  | .nDtypeCons => 66
  | .nDecls => 67
  | .nDecl => 68
  | .nDconstructor => 69
  | .nDType => 70
  | .nConstructorName => 71
  | .nCompOps => 72
  | .nAndFDecls => 73
  | .nAddOps => 74

/- HOL4: num2MMLnonT is unspecified outside the enumeration's range. -/
noncomputable opaque MMLnonTOutside : Nat → MMLnonT := fun _ => bool.ARB

/- HOL4: num2MMLnonT returns the nonterminal at the specified index. -/
noncomputable def num2MMLnonT : Nat → MMLnonT
  | 0 => .nV
  | 1 => .nUQTyOp
  | 2 => .nUQConstructorName
  | 3 => .nTyvarN
  | 4 => .nTypeName
  | 5 => .nTypeList2
  | 6 => .nTypeList1
  | 7 => .nTypeDec
  | 8 => .nTypeAbbrevDec
  | 9 => .nType
  | 10 => .nTyVarList
  | 11 => .nTyOp
  | 12 => .nTopLevelDecs
  | 13 => .nTbaseList
  | 14 => .nTbase
  | 15 => .nStructure
  | 16 => .nStructName
  | 17 => .nSpecLineList
  | 18 => .nSpecLine
  | 19 => .nSignatureValue
  | 20 => .nRelOps
  | 21 => .nPtuple
  | 22 => .nPcons
  | 23 => .nPbaseList1
  | 24 => .nPbase
  | 25 => .nPatternList
  | 26 => .nPattern
  | 27 => .nPas
  | 28 => .nPapp
  | 29 => .nPType
  | 30 => .nPTbase
  | 31 => .nPEsfx
  | 32 => .nPEs
  | 33 => .nPE
  | 34 => .nPConApp
  | 35 => .nOptionalSignatureAscription
  | 36 => .nOptTypEqn
  | 37 => .nOpID
  | 38 => .nNonETopLevelDecs
  | 39 => .nMultOps
  | 40 => .nModPath
  | 41 => .nListOps
  | 42 => .nLetDecs
  | 43 => .nLetDec
  | 44 => .nFQV
  | 45 => .nFDecl
  | 46 => .nEtyped
  | 47 => .nEtuple
  | 48 => .nEseq
  | 49 => .nErel
  | 50 => .nEmult
  | 51 => .nElogicOR
  | 52 => .nElogicAND
  | 53 => .nEliteral
  | 54 => .nElistop
  | 55 => .nElist2
  | 56 => .nElist1
  | 57 => .nEhandle
  | 58 => .nEcomp
  | 59 => .nEbefore
  | 60 => .nEbase
  | 61 => .nEapp
  | 62 => .nEadd
  | 63 => .nE
  | 64 => .nDtypeDecls
  | 65 => .nDtypeDecl
  | 66 => .nDtypeCons
  | 67 => .nDecls
  | 68 => .nDecl
  | 69 => .nDconstructor
  | 70 => .nDType
  | 71 => .nConstructorName
  | 72 => .nCompOps
  | 73 => .nAndFDecls
  | 74 => .nAddOps
  | n => MMLnonTOutside n

/- HOL4: MMLnonT_size x = 0 -/
def MMLnonT_size (_ : MMLnonT) : Nat := 0

/- HOL4: MMLnonT_CASE selects the branch for the nonterminal. -/
def MMLnonT_CASE (n : MMLnonT)
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : α)
    (a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 : α)
    (a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 : α)
    (a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 : α)
    (a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 : α)
    (a50 a51 a52 a53 a54 a55 a56 a57 a58 a59 : α)
    (a60 a61 a62 a63 a64 a65 a66 a67 a68 a69 : α)
    (a70 a71 a72 a73 a74 : α) : α :=
  match n with
  | .nV => a0
  | .nUQTyOp => a1
  | .nUQConstructorName => a2
  | .nTyvarN => a3
  | .nTypeName => a4
  | .nTypeList2 => a5
  | .nTypeList1 => a6
  | .nTypeDec => a7
  | .nTypeAbbrevDec => a8
  | .nType => a9
  | .nTyVarList => a10
  | .nTyOp => a11
  | .nTopLevelDecs => a12
  | .nTbaseList => a13
  | .nTbase => a14
  | .nStructure => a15
  | .nStructName => a16
  | .nSpecLineList => a17
  | .nSpecLine => a18
  | .nSignatureValue => a19
  | .nRelOps => a20
  | .nPtuple => a21
  | .nPcons => a22
  | .nPbaseList1 => a23
  | .nPbase => a24
  | .nPatternList => a25
  | .nPattern => a26
  | .nPas => a27
  | .nPapp => a28
  | .nPType => a29
  | .nPTbase => a30
  | .nPEsfx => a31
  | .nPEs => a32
  | .nPE => a33
  | .nPConApp => a34
  | .nOptionalSignatureAscription => a35
  | .nOptTypEqn => a36
  | .nOpID => a37
  | .nNonETopLevelDecs => a38
  | .nMultOps => a39
  | .nModPath => a40
  | .nListOps => a41
  | .nLetDecs => a42
  | .nLetDec => a43
  | .nFQV => a44
  | .nFDecl => a45
  | .nEtyped => a46
  | .nEtuple => a47
  | .nEseq => a48
  | .nErel => a49
  | .nEmult => a50
  | .nElogicOR => a51
  | .nElogicAND => a52
  | .nEliteral => a53
  | .nElistop => a54
  | .nElist2 => a55
  | .nElist1 => a56
  | .nEhandle => a57
  | .nEcomp => a58
  | .nEbefore => a59
  | .nEbase => a60
  | .nEapp => a61
  | .nEadd => a62
  | .nE => a63
  | .nDtypeDecls => a64
  | .nDtypeDecl => a65
  | .nDtypeCons => a66
  | .nDecls => a67
  | .nDecl => a68
  | .nDconstructor => a69
  | .nDType => a70
  | .nConstructorName => a71
  | .nCompOps => a72
  | .nAndFDecls => a73
  | .nAddOps => a74

/- HOL4: Type NT = ``:MMLnonT inf`` -/
abbrev NT := grammar.inf MMLnonT

/- HOL4: Overload mkNT = ``INL : MMLnonT -> NT`` -/
abbrev mkNT : MMLnonT → NT := Sum.inl

/- HOL4: Overload NN = ``\nt. NT (mkNT nt)`` -/
abbrev NN (n : MMLnonT) : grammar.symbol token MMLnonT := .NT (mkNT n)

/- HOL4: Overload TK = ``TOK : token -> (token,MMLnonT)grammar$symbol`` -/
abbrev TK : token → grammar.symbol token MMLnonT := grammar.symbol.TOK

/- HOL4: Type mlptree = ``:(token, MMLnonT, locs) parsetree`` -/
abbrev mlptree := grammar.parsetree token MMLnonT location.locs

/- HOL4: cmlG =
  <|start := mkNT nTopLevelDecs;
    rules :=
      FEMPTY⟨
        mkNT nNonETopLevelDecs ↦ {[NN nDecl; NN nNonETopLevelDecs]} ∪ {[TK SemicolonT; NN nTopLevelDecs]} ∪ {[]};
        mkNT nTopLevelDecs ↦
          {[NN nE; TK SemicolonT; NN nTopLevelDecs]} ∪ {[NN nDecl; NN nNonETopLevelDecs]} ∪
          {[TK SemicolonT; NN nTopLevelDecs]} ∪ {[]};
        mkNT nStructure ↦
          {[TK StructureT; NN nStructName; NN nOptionalSignatureAscription; TK EqualsT; TK StructT; NN nDecls; TK EndT]};
        mkNT nDecls ↦ {[NN nDecl; NN nDecls]} ∪ {[TK SemicolonT; NN nDecls]} ∪ {[]};
        mkNT nDecl ↦
          {[TK ValT; NN nPattern; TK EqualsT; NN nE]} ∪ {[TK FunT; NN nAndFDecls]} ∪ {[NN nTypeDec]} ∪
          {[TK ExceptionT; NN nDconstructor]} ∪ {[NN nTypeAbbrevDec]} ∪
          {[TK LocalT; NN nDecls; TK InT; NN nDecls; TK EndT]} ∪ {[NN nStructure]} ∪ {[TK OpenT; NN nModPath]};
        mkNT nOptionalSignatureAscription ↦ {[TK SealT; NN nSignatureValue]} ∪ {[]};
        mkNT nSignatureValue ↦ {[TK SigT; NN nSpecLineList; TK EndT]};
        mkNT nSpecLineList ↦ {[NN nSpecLine; NN nSpecLineList]} ∪ {[TK SemicolonT; NN nSpecLineList]} ∪ {[]};
        mkNT nOptTypEqn ↦ {[TK EqualsT; NN nType]} ∪ {[]};
        mkNT nSpecLine ↦
          {[TK ValT; NN nV; TK ColonT; NN nType]} ∪ {[TK TypeT; NN nTypeName; NN nOptTypEqn]} ∪
          {[TK ExceptionT; NN nDconstructor]} ∪ {[NN nTypeDec]};
        mkNT nModPath ↦ {[NN nStructName]} ∪ {[TK (LongidT path s)] | validModPath path ∧ validModName s};
        mkNT nStructName ↦ {[TK (AlphaT s)] | s ≠ «»}; mkNT nPEs ↦ {[NN nPattern; TK DarrowT; NN nPE]};
        mkNT nPEsfx ↦ {[]} ∪ {[TK HandleT; NN nPEs]} ∪ {[TK BarT; NN nPEs]};
        mkNT nPE ↦
          {[TK CaseT; NN nE; TK OfT; NN nPEs]} ∪ {[TK IfT; NN nE; TK ThenT; NN nE; TK ElseT; NN nPE]} ∪
          {[TK FnT; NN nPattern; TK DarrowT; NN nE]} ∪ {[TK RaiseT; NN nPE]} ∪ {[NN nElogicOR; NN nPEsfx]};
        mkNT nPbaseList1 ↦ {[NN nPbase]} ∪ {[NN nPbase; NN nPbaseList1]};
        mkNT nPatternList ↦ {[NN nPattern]} ∪ {[NN nPattern; TK CommaT; NN nPatternList]};
        mkNT nPtuple ↦ {[TK LparT; TK RparT]} ∪ {[TK LparT; NN nPatternList; TK RparT]};
        mkNT nPattern ↦ {[NN nPas]} ∪ {[NN nPas; TK ColonT; NN nType]};
        mkNT nPas ↦ {[NN nV; TK AsT; NN nPcons]} ∪ {[NN nPcons]};
        mkNT nPcons ↦ {[NN nPapp; TK (SymbolT «::»); NN nPcons]} ∪ {[NN nPapp]};
        mkNT nPapp ↦ {[NN nPConApp; NN nPbase]} ∪ {[NN nPbase]};
        mkNT nPConApp ↦ {[NN nConstructorName]} ∪ {[NN nPConApp; NN nPbase]};
        mkNT nPbase ↦
          {[NN nV]} ∪ {[NN nConstructorName]} ∪ {[TK (IntT i)] | T} ∪ {[TK (StringT m)] | T} ∪ {[TK (CharT c)] | T} ∪
          {[NN nPtuple]} ∪ {[TK UnderbarT]} ∪ {[TK LbrackT; TK RbrackT]} ∪ {[TK LbrackT; NN nPatternList; TK RbrackT]} ∪
          {[TK OpT; NN nOpID]}; mkNT nLetDecs ↦ {[NN nLetDec; NN nLetDecs]} ∪ {[TK SemicolonT; NN nLetDecs]} ∪ {[]};
        mkNT nLetDec ↦
          {[TK ValT; NN nPattern; TK EqualsT; NN nE]} ∪ {[TK FunT; NN nAndFDecls]} ∪ {[TK OpenT; NN nModPath]};
        mkNT nAndFDecls ↦ {[NN nFDecl]} ∪ {[NN nAndFDecls; TK AndT; NN nFDecl]};
        mkNT nFDecl ↦
          {[NN nV; NN nPbaseList1; TK EqualsT; NN nE]} ∪
          {[NN nV; NN nPbaseList1; TK ColonT; NN nType; TK EqualsT; NN nE]};
        mkNT nE ↦
          {[TK IfT; NN nE; TK ThenT; NN nE; TK ElseT; NN nE]} ∪ {[TK CaseT; NN nE; TK OfT; NN nPEs]} ∪
          {[TK FnT; NN nPattern; TK DarrowT; NN nE]} ∪ {[TK RaiseT; NN nE]} ∪ {[NN nEhandle]};
        mkNT nEhandle ↦ {[NN nElogicOR]} ∪ {[NN nElogicOR; TK HandleT; NN nPEs]};
        mkNT nElogicOR ↦ {[NN nElogicOR; TK OrelseT; NN nElogicAND]} ∪ {[NN nElogicAND]};
        mkNT nElogicAND ↦ {[NN nElogicAND; TK AndalsoT; NN nEtyped]} ∪ {[NN nEtyped]};
        mkNT nEtyped ↦ {[NN nEbefore]} ∪ {[NN nEbefore; TK ColonT; NN nType]};
        mkNT nEbefore ↦ {[NN nEbefore; TK (AlphaT «before»); NN nEcomp]} ∪ {[NN nEcomp]};
        mkNT nEcomp ↦ {[NN nEcomp; NN nCompOps; NN nErel]} ∪ {[NN nErel]};
        mkNT nErel ↦ {[NN nErel; NN nRelOps; NN nElistop]} ∪ {[NN nElistop]};
        mkNT nElistop ↦ {[NN nEadd; NN nListOps; NN nElistop]} ∪ {[NN nEadd]};
        mkNT nEadd ↦ {[NN nEadd; NN nAddOps; NN nEmult]} ∪ {[NN nEmult]};
        mkNT nEmult ↦ {[NN nEmult; NN nMultOps; NN nEapp]} ∪ {[NN nEapp]};
        mkNT nListOps ↦ {[TK (SymbolT s)] | validListSym (explode s)};
        mkNT nCompOps ↦ {[TK (AlphaT «o»)]} ∪ {[TK (SymbolT «:=»)]};
        mkNT nRelOps ↦ {[TK (SymbolT s)] | validRelSym (explode s)} ∪ {[TK EqualsT]};
        mkNT nAddOps ↦ {[TK (SymbolT s)] | validAddSym (explode s)};
        mkNT nMultOps ↦
          {[TK (AlphaT «div»)]; [TK (AlphaT «mod»)]; [TK StarT]} ∪ {[TK (SymbolT s)] | validMultSym (explode s)};
        mkNT nEapp ↦ {[NN nEapp; NN nEbase]} ∪ {[NN nEbase]};
        mkNT nElist1 ↦ {[NN nE]} ∪ {[NN nE; TK CommaT; NN nElist1]}; mkNT nElist2 ↦ {[NN nE; TK CommaT; NN nElist1]};
        mkNT nEtuple ↦ {[TK LparT; NN nElist2; TK RparT]}; mkNT nEseq ↦ {[NN nE; TK SemicolonT; NN nEseq]} ∪ {[NN nE]};
        mkNT nEbase ↦
          {[TK LparT; NN nEseq; TK RparT]} ∪ {[NN nEtuple]} ∪ {[TK LparT; TK RparT]} ∪ {[NN nFQV]} ∪
          {[NN nConstructorName]} ∪ {[NN nEliteral]} ∪ {[TK LetT; NN nLetDecs; TK InT; NN nEseq; TK EndT]} ∪
          {[TK LbrackT; TK RbrackT]} ∪ {[TK LbrackT; NN nElist1; TK RbrackT]} ∪ {[TK OpT; NN nOpID]};
        mkNT nEliteral ↦
          {[TK (IntT i)] | T} ∪ {[TK (CharT c)] | T} ∪ {[TK (StringT m)] | T} ∪ {[TK (WordT n)] | T} ∪
          {[TK (FFIT m)] | T};
        mkNT nOpID ↦
          {[TK (LongidT str s)] | (str,s) | s ≠ «»} ∪ {[TK (AlphaT s)] | s ≠ «»} ∪ {[TK (SymbolT s)] | s ≠ «»} ∪
          {[TK StarT]} ∪ {[TK EqualsT]};
        mkNT nFQV ↦
          {[NN nV]} ∪ {[TK (LongidT str s)] | (str,s) | s ≠ «» ∧ (isAlpha (strsub s 0) ⇒ ¬isUpper (strsub s 0))};
        mkNT nV ↦
          {[TK (AlphaT s)] | s ∉ {«before»; «div»; «mod»; «o»} ∧ s ≠ «» ∧ ¬isUpper (strsub s 0)} ∪
          {[TK (SymbolT s)] | validPrefixSym (explode s)};
        mkNT nConstructorName ↦
          {[NN nUQConstructorName]} ∪
          {[TK (LongidT str s)] | (str,s) | s ≠ «» ∧ isAlpha (strsub s 0) ∧ isUpper (strsub s 0)};
        mkNT nUQConstructorName ↦ {[TK (AlphaT s)] | s ≠ «» ∧ isUpper (strsub s 0)};
        mkNT nTypeAbbrevDec ↦ {[TK TypeT; NN nTypeName; TK EqualsT; NN nType]};
        mkNT nTypeDec ↦ {[TK DatatypeT; NN nDtypeDecls]};
        mkNT nDtypeDecls ↦ {[NN nDtypeDecl]} ∪ {[NN nDtypeDecls; TK AndT; NN nDtypeDecl]};
        mkNT nDtypeDecl ↦ {[NN nTypeName; TK EqualsT; NN nDtypeCons]};
        mkNT nDtypeCons ↦ {[NN nDconstructor]} ∪ {[NN nDtypeCons; TK BarT; NN nDconstructor]};
        mkNT nDconstructor ↦ {[NN nUQConstructorName; NN nTbaseList]};
        mkNT nTyVarList ↦ {[NN nTyvarN]} ∪ {[NN nTyVarList; TK CommaT; NN nTyvarN]};
        mkNT nTypeName ↦
          {[NN nUQTyOp]} ∪ {[TK LparT; NN nTyVarList; TK RparT; NN nUQTyOp]} ∪ {[TK (TyvarT m); NN nUQTyOp] | T};
        mkNT nPTbase ↦ {[TK (TyvarT m)] | T} ∪ {[NN nTyOp]} ∪ {[TK LparT; NN nType; TK RparT]};
        mkNT nTbaseList ↦ {[]} ∪ {[NN nPTbase; NN nTbaseList]};
        mkNT nType ↦ {[NN nPType]} ∪ {[NN nPType; TK ArrowT; NN nType]};
        mkNT nPType ↦ {[NN nDType; TK StarT; NN nPType]} ∪ {[NN nDType]};
        mkNT nDType ↦ {[NN nDType; NN nTyOp]} ∪ {[NN nTbase]};
        mkNT nTbase ↦
          {[TK (TyvarT m)] | T} ∪ {[NN nTyOp]} ∪ {[TK LparT; NN nTypeList2; TK RparT; NN nTyOp]} ∪
          {[TK LparT; NN nType; TK RparT]}; mkNT nTypeList2 ↦ {[NN nType; TK CommaT; NN nTypeList1]};
        mkNT nTypeList1 ↦ {[NN nType]} ∪ {[NN nType; TK CommaT; NN nTypeList1]};
        mkNT nTyOp ↦ {[NN nUQTyOp]} ∪ {[TK (LongidT p m)] | T}; mkNT nTyvarN ↦ {[TK (TyvarT m)] | T};
        mkNT nUQTyOp ↦ {[TK (AlphaT m)] | T} ∪ {[TK (SymbolT m)] | T}
      ⟩|> -/
private def cmlProduction : MMLnonT → List (grammar.symbol token MMLnonT) → Prop
  | .nNonETopLevelDecs, rhs => rhs ∈ [[NN .nDecl, NN .nNonETopLevelDecs], [TK .SemicolonT, NN .nTopLevelDecs], []]
  | .nTopLevelDecs, rhs => rhs ∈ [[NN .nE, TK .SemicolonT, NN .nTopLevelDecs], [NN .nDecl, NN .nNonETopLevelDecs], [TK .SemicolonT, NN .nTopLevelDecs], []]
  | .nStructure, rhs => rhs ∈ [[TK .StructureT, NN .nStructName, NN .nOptionalSignatureAscription, TK .EqualsT, TK .StructT, NN .nDecls, TK .EndT]]
  | .nDecls, rhs => rhs ∈ [[NN .nDecl, NN .nDecls], [TK .SemicolonT, NN .nDecls], []]
  | .nDecl, rhs => rhs ∈ [[TK .ValT, NN .nPattern, TK .EqualsT, NN .nE], [TK .FunT, NN .nAndFDecls], [NN .nTypeDec], [TK .ExceptionT, NN .nDconstructor], [NN .nTypeAbbrevDec], [TK .LocalT, NN .nDecls, TK .InT, NN .nDecls, TK .EndT], [NN .nStructure], [TK .OpenT, NN .nModPath]]
  | .nOptionalSignatureAscription, rhs => rhs ∈ [[TK .SealT, NN .nSignatureValue], []]
  | .nSignatureValue, rhs => rhs ∈ [[TK .SigT, NN .nSpecLineList, TK .EndT]]
  | .nSpecLineList, rhs => rhs ∈ [[NN .nSpecLine, NN .nSpecLineList], [TK .SemicolonT, NN .nSpecLineList], []]
  | .nOptTypEqn, rhs => rhs ∈ [[TK .EqualsT, NN .nType], []]
  | .nSpecLine, rhs => rhs ∈ [[TK .ValT, NN .nV, TK .ColonT, NN .nType], [TK .TypeT, NN .nTypeName, NN .nOptTypEqn], [TK .ExceptionT, NN .nDconstructor], [NN .nTypeDec]]
  | .nModPath, rhs => rhs ∈ [[NN .nStructName]] ∨
      (∃ (path : tokens.path) (s : mlstring.mlstring), rhs = [TK (.LongidT path s)] ∧ (validModPath path ∧ validModName s))
  | .nStructName, rhs => (∃ (s : mlstring.mlstring), rhs = [TK (.AlphaT s)] ∧ (s ≠ (.implode [])))
  | .nPEs, rhs => rhs ∈ [[NN .nPattern, TK .DarrowT, NN .nPE]]
  | .nPEsfx, rhs => rhs ∈ [[], [TK .HandleT, NN .nPEs], [TK .BarT, NN .nPEs]]
  | .nPE, rhs => rhs ∈ [[TK .CaseT, NN .nE, TK .OfT, NN .nPEs], [TK .IfT, NN .nE, TK .ThenT, NN .nE, TK .ElseT, NN .nPE], [TK .FnT, NN .nPattern, TK .DarrowT, NN .nE], [TK .RaiseT, NN .nPE], [NN .nElogicOR, NN .nPEsfx]]
  | .nPbaseList1, rhs => rhs ∈ [[NN .nPbase], [NN .nPbase, NN .nPbaseList1]]
  | .nPatternList, rhs => rhs ∈ [[NN .nPattern], [NN .nPattern, TK .CommaT, NN .nPatternList]]
  | .nPtuple, rhs => rhs ∈ [[TK .LparT, TK .RparT], [TK .LparT, NN .nPatternList, TK .RparT]]
  | .nPattern, rhs => rhs ∈ [[NN .nPas], [NN .nPas, TK .ColonT, NN .nType]]
  | .nPas, rhs => rhs ∈ [[NN .nV, TK .AsT, NN .nPcons], [NN .nPcons]]
  | .nPcons, rhs => rhs ∈ [[NN .nPapp, TK (.SymbolT (mlstring.ofString "::")), NN .nPcons], [NN .nPapp]]
  | .nPapp, rhs => rhs ∈ [[NN .nPConApp, NN .nPbase], [NN .nPbase]]
  | .nPConApp, rhs => rhs ∈ [[NN .nConstructorName], [NN .nPConApp, NN .nPbase]]
  | .nPbase, rhs => rhs ∈ [[NN .nV], [NN .nConstructorName], [NN .nPtuple], [TK .UnderbarT], [TK .LbrackT, TK .RbrackT], [TK .LbrackT, NN .nPatternList, TK .RbrackT], [TK .OpT, NN .nOpID]] ∨
      (∃ (i : Int), rhs = [TK (.IntT i)]) ∨
      (∃ (m : mlstring.mlstring), rhs = [TK (.StringT m)]) ∨
      (∃ (c : string.char), rhs = [TK (.CharT c)])
  | .nLetDecs, rhs => rhs ∈ [[NN .nLetDec, NN .nLetDecs], [TK .SemicolonT, NN .nLetDecs], []]
  | .nLetDec, rhs => rhs ∈ [[TK .ValT, NN .nPattern, TK .EqualsT, NN .nE], [TK .FunT, NN .nAndFDecls], [TK .OpenT, NN .nModPath]]
  | .nAndFDecls, rhs => rhs ∈ [[NN .nFDecl], [NN .nAndFDecls, TK .AndT, NN .nFDecl]]
  | .nFDecl, rhs => rhs ∈ [[NN .nV, NN .nPbaseList1, TK .EqualsT, NN .nE], [NN .nV, NN .nPbaseList1, TK .ColonT, NN .nType, TK .EqualsT, NN .nE]]
  | .nE, rhs => rhs ∈ [[TK .IfT, NN .nE, TK .ThenT, NN .nE, TK .ElseT, NN .nE], [TK .CaseT, NN .nE, TK .OfT, NN .nPEs], [TK .FnT, NN .nPattern, TK .DarrowT, NN .nE], [TK .RaiseT, NN .nE], [NN .nEhandle]]
  | .nEhandle, rhs => rhs ∈ [[NN .nElogicOR], [NN .nElogicOR, TK .HandleT, NN .nPEs]]
  | .nElogicOR, rhs => rhs ∈ [[NN .nElogicOR, TK .OrelseT, NN .nElogicAND], [NN .nElogicAND]]
  | .nElogicAND, rhs => rhs ∈ [[NN .nElogicAND, TK .AndalsoT, NN .nEtyped], [NN .nEtyped]]
  | .nEtyped, rhs => rhs ∈ [[NN .nEbefore], [NN .nEbefore, TK .ColonT, NN .nType]]
  | .nEbefore, rhs => rhs ∈ [[NN .nEbefore, TK (.AlphaT (mlstring.ofString "before")), NN .nEcomp], [NN .nEcomp]]
  | .nEcomp, rhs => rhs ∈ [[NN .nEcomp, NN .nCompOps, NN .nErel], [NN .nErel]]
  | .nErel, rhs => rhs ∈ [[NN .nErel, NN .nRelOps, NN .nElistop], [NN .nElistop]]
  | .nElistop, rhs => rhs ∈ [[NN .nEadd, NN .nListOps, NN .nElistop], [NN .nEadd]]
  | .nEadd, rhs => rhs ∈ [[NN .nEadd, NN .nAddOps, NN .nEmult], [NN .nEmult]]
  | .nEmult, rhs => rhs ∈ [[NN .nEmult, NN .nMultOps, NN .nEapp], [NN .nEapp]]
  | .nListOps, rhs => (∃ (s : mlstring.mlstring), rhs = [TK (.SymbolT s)] ∧ (validListSym (mlstring.explode s)))
  | .nCompOps, rhs => rhs ∈ [[TK (.AlphaT (mlstring.ofString "o"))], [TK (.SymbolT (mlstring.ofString ":="))]]
  | .nRelOps, rhs => rhs ∈ [[TK .EqualsT]] ∨
      (∃ (s : mlstring.mlstring), rhs = [TK (.SymbolT s)] ∧ (validRelSym (mlstring.explode s)))
  | .nAddOps, rhs => (∃ (s : mlstring.mlstring), rhs = [TK (.SymbolT s)] ∧ (validAddSym (mlstring.explode s)))
  | .nMultOps, rhs => rhs ∈ [[TK (.AlphaT (mlstring.ofString "div"))], [TK (.AlphaT (mlstring.ofString "mod"))], [TK .StarT]] ∨
      (∃ (s : mlstring.mlstring), rhs = [TK (.SymbolT s)] ∧ (validMultSym (mlstring.explode s)))
  | .nEapp, rhs => rhs ∈ [[NN .nEapp, NN .nEbase], [NN .nEbase]]
  | .nElist1, rhs => rhs ∈ [[NN .nE], [NN .nE, TK .CommaT, NN .nElist1]]
  | .nElist2, rhs => rhs ∈ [[NN .nE, TK .CommaT, NN .nElist1]]
  | .nEtuple, rhs => rhs ∈ [[TK .LparT, NN .nElist2, TK .RparT]]
  | .nEseq, rhs => rhs ∈ [[NN .nE, TK .SemicolonT, NN .nEseq], [NN .nE]]
  | .nEbase, rhs => rhs ∈ [[TK .LparT, NN .nEseq, TK .RparT], [NN .nEtuple], [TK .LparT, TK .RparT], [NN .nFQV], [NN .nConstructorName], [NN .nEliteral], [TK .LetT, NN .nLetDecs, TK .InT, NN .nEseq, TK .EndT], [TK .LbrackT, TK .RbrackT], [TK .LbrackT, NN .nElist1, TK .RbrackT], [TK .OpT, NN .nOpID]]
  | .nEliteral, rhs => (∃ (i : Int), rhs = [TK (.IntT i)]) ∨
      (∃ (c : string.char), rhs = [TK (.CharT c)]) ∨
      (∃ (m : mlstring.mlstring), rhs = [TK (.StringT m)]) ∨
      (∃ (n : Nat), rhs = [TK (.WordT n)]) ∨
      (∃ (m : mlstring.mlstring), rhs = [TK (.FFIT m)])
  | .nOpID, rhs => rhs ∈ [[TK .StarT], [TK .EqualsT]] ∨
      (∃ (str : tokens.path) (s : mlstring.mlstring), rhs = [TK (.LongidT str s)] ∧ (s ≠ (.implode []))) ∨
      (∃ (s : mlstring.mlstring), rhs = [TK (.AlphaT s)] ∧ (s ≠ (.implode []))) ∨
      (∃ (s : mlstring.mlstring), rhs = [TK (.SymbolT s)] ∧ (s ≠ (.implode [])))
  | .nFQV, rhs => rhs ∈ [[NN .nV]] ∨
      (∃ (str : tokens.path) (s : mlstring.mlstring), rhs = [TK (.LongidT str s)] ∧ (s ≠ (.implode []) ∧ (isAlpha (mlstring.strsub s 0) → ¬isUpper (mlstring.strsub s 0))))
  | .nV, rhs => (∃ (s : mlstring.mlstring), rhs = [TK (.AlphaT s)] ∧ (s ∉ [(mlstring.ofString "before"), (mlstring.ofString "div"), (mlstring.ofString "mod"), (mlstring.ofString "o")] ∧ s ≠ (.implode []) ∧ ¬isUpper (mlstring.strsub s 0))) ∨
      (∃ (s : mlstring.mlstring), rhs = [TK (.SymbolT s)] ∧ (validPrefixSym (mlstring.explode s)))
  | .nConstructorName, rhs => rhs ∈ [[NN .nUQConstructorName]] ∨
      (∃ (str : tokens.path) (s : mlstring.mlstring), rhs = [TK (.LongidT str s)] ∧ (s ≠ (.implode []) ∧ isAlpha (mlstring.strsub s 0) ∧ isUpper (mlstring.strsub s 0)))
  | .nUQConstructorName, rhs => (∃ (s : mlstring.mlstring), rhs = [TK (.AlphaT s)] ∧ (s ≠ (.implode []) ∧ isUpper (mlstring.strsub s 0)))
  | .nTypeAbbrevDec, rhs => rhs ∈ [[TK .TypeT, NN .nTypeName, TK .EqualsT, NN .nType]]
  | .nTypeDec, rhs => rhs ∈ [[TK .DatatypeT, NN .nDtypeDecls]]
  | .nDtypeDecls, rhs => rhs ∈ [[NN .nDtypeDecl], [NN .nDtypeDecls, TK .AndT, NN .nDtypeDecl]]
  | .nDtypeDecl, rhs => rhs ∈ [[NN .nTypeName, TK .EqualsT, NN .nDtypeCons]]
  | .nDtypeCons, rhs => rhs ∈ [[NN .nDconstructor], [NN .nDtypeCons, TK .BarT, NN .nDconstructor]]
  | .nDconstructor, rhs => rhs ∈ [[NN .nUQConstructorName, NN .nTbaseList]]
  | .nTyVarList, rhs => rhs ∈ [[NN .nTyvarN], [NN .nTyVarList, TK .CommaT, NN .nTyvarN]]
  | .nTypeName, rhs => rhs ∈ [[NN .nUQTyOp], [TK .LparT, NN .nTyVarList, TK .RparT, NN .nUQTyOp]] ∨
      (∃ (m : mlstring.mlstring), rhs = [TK (.TyvarT m), NN .nUQTyOp])
  | .nPTbase, rhs => rhs ∈ [[NN .nTyOp], [TK .LparT, NN .nType, TK .RparT]] ∨
      (∃ (m : mlstring.mlstring), rhs = [TK (.TyvarT m)])
  | .nTbaseList, rhs => rhs ∈ [[], [NN .nPTbase, NN .nTbaseList]]
  | .nType, rhs => rhs ∈ [[NN .nPType], [NN .nPType, TK .ArrowT, NN .nType]]
  | .nPType, rhs => rhs ∈ [[NN .nDType, TK .StarT, NN .nPType], [NN .nDType]]
  | .nDType, rhs => rhs ∈ [[NN .nDType, NN .nTyOp], [NN .nTbase]]
  | .nTbase, rhs => rhs ∈ [[NN .nTyOp], [TK .LparT, NN .nTypeList2, TK .RparT, NN .nTyOp], [TK .LparT, NN .nType, TK .RparT]] ∨
      (∃ (m : mlstring.mlstring), rhs = [TK (.TyvarT m)])
  | .nTypeList2, rhs => rhs ∈ [[NN .nType, TK .CommaT, NN .nTypeList1]]
  | .nTypeList1, rhs => rhs ∈ [[NN .nType], [NN .nType, TK .CommaT, NN .nTypeList1]]
  | .nTyOp, rhs => rhs ∈ [[NN .nUQTyOp]] ∨
      (∃ (p : tokens.path) (m : mlstring.mlstring), rhs = [TK (.LongidT p m)])
  | .nTyvarN, rhs => (∃ (m : mlstring.mlstring), rhs = [TK (.TyvarT m)])
  | .nUQTyOp, rhs => (∃ (m : mlstring.mlstring), rhs = [TK (.AlphaT m)]) ∨
      (∃ (m : mlstring.mlstring), rhs = [TK (.SymbolT m)])

/- HOL4: cmlG has start mkNT nTopLevelDecs and the rule map given by the productions above. -/
noncomputable def cmlG : grammar.grammar token MMLnonT :=
  ⟨mkNT .nTopLevelDecs, finite_map.FUPDATE_LIST finite_map.FEMPTY
    ([
      .nV,
      .nUQTyOp,
      .nUQConstructorName,
      .nTyvarN,
      .nTypeName,
      .nTypeList2,
      .nTypeList1,
      .nTypeDec,
      .nTypeAbbrevDec,
      .nType,
      .nTyVarList,
      .nTyOp,
      .nTopLevelDecs,
      .nTbaseList,
      .nTbase,
      .nStructure,
      .nStructName,
      .nSpecLineList,
      .nSpecLine,
      .nSignatureValue,
      .nRelOps,
      .nPtuple,
      .nPcons,
      .nPbaseList1,
      .nPbase,
      .nPatternList,
      .nPattern,
      .nPas,
      .nPapp,
      .nPType,
      .nPTbase,
      .nPEsfx,
      .nPEs,
      .nPE,
      .nPConApp,
      .nOptionalSignatureAscription,
      .nOptTypEqn,
      .nOpID,
      .nNonETopLevelDecs,
      .nMultOps,
      .nModPath,
      .nListOps,
      .nLetDecs,
      .nLetDec,
      .nFQV,
      .nFDecl,
      .nEtyped,
      .nEtuple,
      .nEseq,
      .nErel,
      .nEmult,
      .nElogicOR,
      .nElogicAND,
      .nEliteral,
      .nElistop,
      .nElist2,
      .nElist1,
      .nEhandle,
      .nEcomp,
      .nEbefore,
      .nEbase,
      .nEapp,
      .nEadd,
      .nE,
      .nDtypeDecls,
      .nDtypeDecl,
      .nDtypeCons,
      .nDecls,
      .nDecl,
      .nDconstructor,
      .nDType,
      .nConstructorName,
      .nCompOps,
      .nAndFDecls,
      .nAddOps
    ].map fun n => (mkNT n, cmlProduction n))⟩

/- HOL4: Definition Ndl_def:
  (Ndl n l = Nd (n, unknown_loc) l) -/
def Ndl (n : grammar.inf β) (l : List (grammar.parsetree α β location.locs)) :
    grammar.parsetree α β location.locs := .Nd (n, location.unknown_loc) l

/- HOL4: Definition Lfl_def:
  (Lfl t = Lf (t, unknown_loc)) -/
def Lfl (t : grammar.symbol α β) : grammar.parsetree α β location.locs :=
  .Lf (t, location.unknown_loc)

/- HOL4: x ≠ y ∨ P ⇔ x = y ⇒ P -/
theorem disjneq (x y : α) (P : Prop) : x ≠ y ∨ P ↔ (x = y → P) := by sorry

/- HOL4: ¬(validAddSym s ∧ validRelSym s) ∧ ¬(validAddSym s ∧ validListSym s) ∧
  ¬(validAddSym s ∧ validPrefixSym s) ∧ ¬(validAddSym s ∧ validMultSym s) ∧
  ¬(validRelSym s ∧ validListSym s) ∧ ¬(validRelSym s ∧ validPrefixSym s) ∧
  ¬(validRelSym s ∧ validMultSym s) ∧ ¬(validListSym s ∧ validPrefixSym s) ∧
  ¬(validListSym s ∧ validMultSym s) ∧ ¬(validPrefixSym s ∧ validMultSym s) -/
theorem validSym_incompatibility (s : string) :
    ¬(validAddSym s ∧ validRelSym s) ∧ ¬(validAddSym s ∧ validListSym s) ∧
    ¬(validAddSym s ∧ validPrefixSym s) ∧ ¬(validAddSym s ∧ validMultSym s) ∧
    ¬(validRelSym s ∧ validListSym s) ∧ ¬(validRelSym s ∧ validPrefixSym s) ∧
    ¬(validRelSym s ∧ validMultSym s) ∧ ¬(validListSym s ∧ validPrefixSym s) ∧
    ¬(validListSym s ∧ validMultSym s) ∧ ¬(validPrefixSym s ∧ validMultSym s) := by sorry

/- HOL4: (nV = nUQTyOp ⇔ F) ∧ (nV = nUQConstructorName ⇔ F) ∧ (nV = nTyvarN ⇔ F) ∧ (nV = nTypeName ⇔ F) ∧
  (nV = nTypeList2 ⇔ F) ∧ (nV = nTypeList1 ⇔ F) ∧ (nV = nTypeDec ⇔ F) ∧ (nV = nTypeAbbrevDec ⇔ F) ∧ (nV = nType ⇔ F) ∧
  (nV = nTyVarList ⇔ F) ∧ (nV = nTyOp ⇔ F) ∧ (nV = nTopLevelDecs ⇔ F) ∧ (nV = nTbaseList ⇔ F) ∧ (nV = nTbase ⇔ F) ∧
  (nV = nStructure ⇔ F) ∧ (nV = nStructName ⇔ F) ∧ (nV = nSpecLineList ⇔ F) ∧ (nV = nSpecLine ⇔ F) ∧
  (nV = nSignatureValue ⇔ F) ∧ (nV = nRelOps ⇔ F) ∧ (nV = nPtuple ⇔ F) ∧ (nV = nPcons ⇔ F) ∧ (nV = nPbaseList1 ⇔ F) ∧
  (nV = nPbase ⇔ F) ∧ (nV = nPatternList ⇔ F) ∧ (nV = nPattern ⇔ F) ∧ (nV = nPas ⇔ F) ∧ (nV = nPapp ⇔ F) ∧
  (nV = nPType ⇔ F) ∧ (nV = nPTbase ⇔ F) ∧ (nV = nPEsfx ⇔ F) ∧ (nV = nPEs ⇔ F) ∧ (nV = nPE ⇔ F) ∧ (nV = nPConApp ⇔ F) ∧
  (nV = nOptionalSignatureAscription ⇔ F) ∧ (nV = nOptTypEqn ⇔ F) ∧ (nV = nOpID ⇔ F) ∧ (nV = nNonETopLevelDecs ⇔ F) ∧
  (nV = nMultOps ⇔ F) ∧ (nV = nModPath ⇔ F) ∧ (nV = nListOps ⇔ F) ∧ (nV = nLetDecs ⇔ F) ∧ (nV = nLetDec ⇔ F) ∧
  (nV = nFQV ⇔ F) ∧ (nV = nFDecl ⇔ F) ∧ (nV = nEtyped ⇔ F) ∧ (nV = nEtuple ⇔ F) ∧ (nV = nEseq ⇔ F) ∧ (nV = nErel ⇔ F) ∧
  (nV = nEmult ⇔ F) ∧ (nV = nElogicOR ⇔ F) ∧ (nV = nElogicAND ⇔ F) ∧ (nV = nEliteral ⇔ F) ∧ (nV = nElistop ⇔ F) ∧
  (nV = nElist2 ⇔ F) ∧ (nV = nElist1 ⇔ F) ∧ (nV = nEhandle ⇔ F) ∧ (nV = nEcomp ⇔ F) ∧ (nV = nEbefore ⇔ F) ∧
  (nV = nEbase ⇔ F) ∧ (nV = nEapp ⇔ F) ∧ (nV = nEadd ⇔ F) ∧ (nV = nE ⇔ F) ∧ (nV = nDtypeDecls ⇔ F) ∧
  (nV = nDtypeDecl ⇔ F) ∧ (nV = nDtypeCons ⇔ F) ∧ (nV = nDecls ⇔ F) ∧ (nV = nDecl ⇔ F) ∧ (nV = nDconstructor ⇔ F) ∧
  (nV = nDType ⇔ F) ∧ (nV = nConstructorName ⇔ F) ∧ (nV = nCompOps ⇔ F) ∧ (nV = nAndFDecls ⇔ F) ∧ (nV = nAddOps ⇔ F) ∧
  (nUQTyOp = nV ⇔ F) ∧ (nUQConstructorName = nV ⇔ F) ∧ (nTyvarN = nV ⇔ F) ∧ (nTypeName = nV ⇔ F) ∧
  (nTypeList2 = nV ⇔ F) ∧ (nTypeList1 = nV ⇔ F) ∧ (nTypeDec = nV ⇔ F) ∧ (nTypeAbbrevDec = nV ⇔ F) ∧ (nType = nV ⇔ F) ∧
  (nTyVarList = nV ⇔ F) ∧ (nTyOp = nV ⇔ F) ∧ (nTopLevelDecs = nV ⇔ F) ∧ (nTbaseList = nV ⇔ F) ∧ (nTbase = nV ⇔ F) ∧
  (nStructure = nV ⇔ F) ∧ (nStructName = nV ⇔ F) ∧ (nSpecLineList = nV ⇔ F) ∧ (nSpecLine = nV ⇔ F) ∧
  (nSignatureValue = nV ⇔ F) ∧ (nRelOps = nV ⇔ F) ∧ (nPtuple = nV ⇔ F) ∧ (nPcons = nV ⇔ F) ∧ (nPbaseList1 = nV ⇔ F) ∧
  (nPbase = nV ⇔ F) ∧ (nPatternList = nV ⇔ F) ∧ (nPattern = nV ⇔ F) ∧ (nPas = nV ⇔ F) ∧ (nPapp = nV ⇔ F) ∧
  (nPType = nV ⇔ F) ∧ (nPTbase = nV ⇔ F) ∧ (nPEsfx = nV ⇔ F) ∧ (nPEs = nV ⇔ F) ∧ (nPE = nV ⇔ F) ∧ (nPConApp = nV ⇔ F) ∧
  (nOptionalSignatureAscription = nV ⇔ F) ∧ (nOptTypEqn = nV ⇔ F) ∧ (nOpID = nV ⇔ F) ∧ (nNonETopLevelDecs = nV ⇔ F) ∧
  (nMultOps = nV ⇔ F) ∧ (nModPath = nV ⇔ F) ∧ (nListOps = nV ⇔ F) ∧ (nLetDecs = nV ⇔ F) ∧ (nLetDec = nV ⇔ F) ∧
  (nFQV = nV ⇔ F) ∧ (nFDecl = nV ⇔ F) ∧ (nEtyped = nV ⇔ F) ∧ (nEtuple = nV ⇔ F) ∧ (nEseq = nV ⇔ F) ∧ (nErel = nV ⇔ F) ∧
  (nEmult = nV ⇔ F) ∧ (nElogicOR = nV ⇔ F) ∧ (nElogicAND = nV ⇔ F) ∧ (nEliteral = nV ⇔ F) ∧ (nElistop = nV ⇔ F) ∧
  (nElist2 = nV ⇔ F) ∧ (nElist1 = nV ⇔ F) ∧ (nEhandle = nV ⇔ F) ∧ (nEcomp = nV ⇔ F) ∧ (nEbefore = nV ⇔ F) ∧
  (nEbase = nV ⇔ F) ∧ (nEapp = nV ⇔ F) ∧ (nEadd = nV ⇔ F) ∧ (nE = nV ⇔ F) ∧ (nDtypeDecls = nV ⇔ F) ∧
  (nDtypeDecl = nV ⇔ F) ∧ (nDtypeCons = nV ⇔ F) ∧ (nDecls = nV ⇔ F) ∧ (nDecl = nV ⇔ F) ∧ (nDconstructor = nV ⇔ F) ∧
  (nDType = nV ⇔ F) ∧ (nConstructorName = nV ⇔ F) ∧ (nCompOps = nV ⇔ F) ∧ (nAndFDecls = nV ⇔ F) ∧ (nAddOps = nV ⇔ F) ∧
  (nUQTyOp = nUQConstructorName ⇔ F) ∧ (nUQTyOp = nTyvarN ⇔ F) ∧ (nUQTyOp = nTypeName ⇔ F) ∧
  (nUQTyOp = nTypeList2 ⇔ F) ∧ (nUQTyOp = nTypeList1 ⇔ F) ∧ (nUQTyOp = nTypeDec ⇔ F) ∧ (nUQTyOp = nTypeAbbrevDec ⇔ F) ∧
  (nUQTyOp = nType ⇔ F) ∧ (nUQTyOp = nTyVarList ⇔ F) ∧ (nUQTyOp = nTyOp ⇔ F) ∧ (nUQTyOp = nTopLevelDecs ⇔ F) ∧
  (nUQTyOp = nTbaseList ⇔ F) ∧ (nUQTyOp = nTbase ⇔ F) ∧ (nUQTyOp = nStructure ⇔ F) ∧ (nUQTyOp = nStructName ⇔ F) ∧
  (nUQTyOp = nSpecLineList ⇔ F) ∧ (nUQTyOp = nSpecLine ⇔ F) ∧ (nUQTyOp = nSignatureValue ⇔ F) ∧
  (nUQTyOp = nRelOps ⇔ F) ∧ (nUQTyOp = nPtuple ⇔ F) ∧ (nUQTyOp = nPcons ⇔ F) ∧ (nUQTyOp = nPbaseList1 ⇔ F) ∧
  (nUQTyOp = nPbase ⇔ F) ∧ (nUQTyOp = nPatternList ⇔ F) ∧ (nUQTyOp = nPattern ⇔ F) ∧ (nUQTyOp = nPas ⇔ F) ∧
  (nUQTyOp = nPapp ⇔ F) ∧ (nUQTyOp = nPType ⇔ F) ∧ (nUQTyOp = nPTbase ⇔ F) ∧ (nUQTyOp = nPEsfx ⇔ F) ∧
  (nUQTyOp = nPEs ⇔ F) ∧ (nUQTyOp = nPE ⇔ F) ∧ (nUQTyOp = nPConApp ⇔ F) ∧ (nUQTyOp = nOptionalSignatureAscription ⇔ F) ∧
  (nUQTyOp = nOptTypEqn ⇔ F) ∧ (nUQTyOp = nOpID ⇔ F) ∧ (nUQTyOp = nNonETopLevelDecs ⇔ F) ∧ (nUQTyOp = nMultOps ⇔ F) ∧
  (nUQTyOp = nModPath ⇔ F) ∧ (nUQTyOp = nListOps ⇔ F) ∧ (nUQTyOp = nLetDecs ⇔ F) ∧ (nUQTyOp = nLetDec ⇔ F) ∧
  (nUQTyOp = nFQV ⇔ F) ∧ (nUQTyOp = nFDecl ⇔ F) ∧ (nUQTyOp = nEtyped ⇔ F) ∧ (nUQTyOp = nEtuple ⇔ F) ∧
  (nUQTyOp = nEseq ⇔ F) ∧ (nUQTyOp = nErel ⇔ F) ∧ (nUQTyOp = nEmult ⇔ F) ∧ (nUQTyOp = nElogicOR ⇔ F) ∧
  (nUQTyOp = nElogicAND ⇔ F) ∧ (nUQTyOp = nEliteral ⇔ F) ∧ (nUQTyOp = nElistop ⇔ F) ∧ (nUQTyOp = nElist2 ⇔ F) ∧
  (nUQTyOp = nElist1 ⇔ F) ∧ (nUQTyOp = nEhandle ⇔ F) ∧ (nUQTyOp = nEcomp ⇔ F) ∧ (nUQTyOp = nEbefore ⇔ F) ∧
  (nUQTyOp = nEbase ⇔ F) ∧ (nUQTyOp = nEapp ⇔ F) ∧ (nUQTyOp = nEadd ⇔ F) ∧ (nUQTyOp = nE ⇔ F) ∧
  (nUQTyOp = nDtypeDecls ⇔ F) ∧ (nUQTyOp = nDtypeDecl ⇔ F) ∧ (nUQTyOp = nDtypeCons ⇔ F) ∧ (nUQTyOp = nDecls ⇔ F) ∧
  (nUQTyOp = nDecl ⇔ F) ∧ (nUQTyOp = nDconstructor ⇔ F) ∧ (nUQTyOp = nDType ⇔ F) ∧ (nUQTyOp = nConstructorName ⇔ F) ∧
  (nUQTyOp = nCompOps ⇔ F) ∧ (nUQTyOp = nAndFDecls ⇔ F) ∧ (nUQTyOp = nAddOps ⇔ F) ∧ (nUQConstructorName = nUQTyOp ⇔ F) ∧
  (nTyvarN = nUQTyOp ⇔ F) ∧ (nTypeName = nUQTyOp ⇔ F) ∧ (nTypeList2 = nUQTyOp ⇔ F) ∧ (nTypeList1 = nUQTyOp ⇔ F) ∧
  (nTypeDec = nUQTyOp ⇔ F) ∧ (nTypeAbbrevDec = nUQTyOp ⇔ F) ∧ (nType = nUQTyOp ⇔ F) ∧ (nTyVarList = nUQTyOp ⇔ F) ∧
  (nTyOp = nUQTyOp ⇔ F) ∧ (nTopLevelDecs = nUQTyOp ⇔ F) ∧ (nTbaseList = nUQTyOp ⇔ F) ∧ (nTbase = nUQTyOp ⇔ F) ∧
  (nStructure = nUQTyOp ⇔ F) ∧ (nStructName = nUQTyOp ⇔ F) ∧ (nSpecLineList = nUQTyOp ⇔ F) ∧ (nSpecLine = nUQTyOp ⇔ F) ∧
  (nSignatureValue = nUQTyOp ⇔ F) ∧ (nRelOps = nUQTyOp ⇔ F) ∧ (nPtuple = nUQTyOp ⇔ F) ∧ (nPcons = nUQTyOp ⇔ F) ∧
  (nPbaseList1 = nUQTyOp ⇔ F) ∧ (nPbase = nUQTyOp ⇔ F) ∧ (nPatternList = nUQTyOp ⇔ F) ∧ (nPattern = nUQTyOp ⇔ F) ∧
  (nPas = nUQTyOp ⇔ F) ∧ (nPapp = nUQTyOp ⇔ F) ∧ (nPType = nUQTyOp ⇔ F) ∧ (nPTbase = nUQTyOp ⇔ F) ∧
  (nPEsfx = nUQTyOp ⇔ F) ∧ (nPEs = nUQTyOp ⇔ F) ∧ (nPE = nUQTyOp ⇔ F) ∧ (nPConApp = nUQTyOp ⇔ F) ∧
  (nOptionalSignatureAscription = nUQTyOp ⇔ F) ∧ (nOptTypEqn = nUQTyOp ⇔ F) ∧ (nOpID = nUQTyOp ⇔ F) ∧
  (nNonETopLevelDecs = nUQTyOp ⇔ F) ∧ (nMultOps = nUQTyOp ⇔ F) ∧ (nModPath = nUQTyOp ⇔ F) ∧ (nListOps = nUQTyOp ⇔ F) ∧
  (nLetDecs = nUQTyOp ⇔ F) ∧ (nLetDec = nUQTyOp ⇔ F) ∧ (nFQV = nUQTyOp ⇔ F) ∧ (nFDecl = nUQTyOp ⇔ F) ∧
  (nEtyped = nUQTyOp ⇔ F) ∧ (nEtuple = nUQTyOp ⇔ F) ∧ (nEseq = nUQTyOp ⇔ F) ∧ (nErel = nUQTyOp ⇔ F) ∧
  (nEmult = nUQTyOp ⇔ F) ∧ (nElogicOR = nUQTyOp ⇔ F) ∧ (nElogicAND = nUQTyOp ⇔ F) ∧ (nEliteral = nUQTyOp ⇔ F) ∧
  (nElistop = nUQTyOp ⇔ F) ∧ (nElist2 = nUQTyOp ⇔ F) ∧ (nElist1 = nUQTyOp ⇔ F) ∧ (nEhandle = nUQTyOp ⇔ F) ∧
  (nEcomp = nUQTyOp ⇔ F) ∧ (nEbefore = nUQTyOp ⇔ F) ∧ (nEbase = nUQTyOp ⇔ F) ∧ (nEapp = nUQTyOp ⇔ F) ∧
  (nEadd = nUQTyOp ⇔ F) ∧ (nE = nUQTyOp ⇔ F) ∧ (nDtypeDecls = nUQTyOp ⇔ F) ∧ (nDtypeDecl = nUQTyOp ⇔ F) ∧
  (nDtypeCons = nUQTyOp ⇔ F) ∧ (nDecls = nUQTyOp ⇔ F) ∧ (nDecl = nUQTyOp ⇔ F) ∧ (nDconstructor = nUQTyOp ⇔ F) ∧
  (nDType = nUQTyOp ⇔ F) ∧ (nConstructorName = nUQTyOp ⇔ F) ∧ (nCompOps = nUQTyOp ⇔ F) ∧ (nAndFDecls = nUQTyOp ⇔ F) ∧
  (nAddOps = nUQTyOp ⇔ F) ∧ (nUQConstructorName = nTyvarN ⇔ F) ∧ (nUQConstructorName = nTypeName ⇔ F) ∧
  (nUQConstructorName = nTypeList2 ⇔ F) ∧ (nUQConstructorName = nTypeList1 ⇔ F) ∧ (nUQConstructorName = nTypeDec ⇔ F) ∧
  (nUQConstructorName = nTypeAbbrevDec ⇔ F) ∧ (nUQConstructorName = nType ⇔ F) ∧ (nUQConstructorName = nTyVarList ⇔ F) ∧
  (nUQConstructorName = nTyOp ⇔ F) ∧ (nUQConstructorName = nTopLevelDecs ⇔ F) ∧ (nUQConstructorName = nTbaseList ⇔ F) ∧
  (nUQConstructorName = nTbase ⇔ F) ∧ (nUQConstructorName = nStructure ⇔ F) ∧ (nUQConstructorName = nStructName ⇔ F) ∧
  (nUQConstructorName = nSpecLineList ⇔ F) ∧ (nUQConstructorName = nSpecLine ⇔ F) ∧
  (nUQConstructorName = nSignatureValue ⇔ F) ∧ (nUQConstructorName = nRelOps ⇔ F) ∧ (nUQConstructorName = nPtuple ⇔ F) ∧
  (nUQConstructorName = nPcons ⇔ F) ∧ (nUQConstructorName = nPbaseList1 ⇔ F) ∧ (nUQConstructorName = nPbase ⇔ F) ∧
  (nUQConstructorName = nPatternList ⇔ F) ∧ (nUQConstructorName = nPattern ⇔ F) ∧ (nUQConstructorName = nPas ⇔ F) ∧
  (nUQConstructorName = nPapp ⇔ F) ∧ (nUQConstructorName = nPType ⇔ F) ∧ (nUQConstructorName = nPTbase ⇔ F) ∧
  (nUQConstructorName = nPEsfx ⇔ F) ∧ (nUQConstructorName = nPEs ⇔ F) ∧ (nUQConstructorName = nPE ⇔ F) ∧
  (nUQConstructorName = nPConApp ⇔ F) ∧ (nUQConstructorName = nOptionalSignatureAscription ⇔ F) ∧
  (nUQConstructorName = nOptTypEqn ⇔ F) ∧ (nUQConstructorName = nOpID ⇔ F) ∧
  (nUQConstructorName = nNonETopLevelDecs ⇔ F) ∧ (nUQConstructorName = nMultOps ⇔ F) ∧
  (nUQConstructorName = nModPath ⇔ F) ∧ (nUQConstructorName = nListOps ⇔ F) ∧ (nUQConstructorName = nLetDecs ⇔ F) ∧
  (nUQConstructorName = nLetDec ⇔ F) ∧ (nUQConstructorName = nFQV ⇔ F) ∧ (nUQConstructorName = nFDecl ⇔ F) ∧
  (nUQConstructorName = nEtyped ⇔ F) ∧ (nUQConstructorName = nEtuple ⇔ F) ∧ (nUQConstructorName = nEseq ⇔ F) ∧
  (nUQConstructorName = nErel ⇔ F) ∧ (nUQConstructorName = nEmult ⇔ F) ∧ (nUQConstructorName = nElogicOR ⇔ F) ∧
  (nUQConstructorName = nElogicAND ⇔ F) ∧ (nUQConstructorName = nEliteral ⇔ F) ∧ (nUQConstructorName = nElistop ⇔ F) ∧
  (nUQConstructorName = nElist2 ⇔ F) ∧ (nUQConstructorName = nElist1 ⇔ F) ∧ (nUQConstructorName = nEhandle ⇔ F) ∧
  (nUQConstructorName = nEcomp ⇔ F) ∧ (nUQConstructorName = nEbefore ⇔ F) ∧ (nUQConstructorName = nEbase ⇔ F) ∧
  (nUQConstructorName = nEapp ⇔ F) ∧ (nUQConstructorName = nEadd ⇔ F) ∧ (nUQConstructorName = nE ⇔ F) ∧
  (nUQConstructorName = nDtypeDecls ⇔ F) ∧ (nUQConstructorName = nDtypeDecl ⇔ F) ∧
  (nUQConstructorName = nDtypeCons ⇔ F) ∧ (nUQConstructorName = nDecls ⇔ F) ∧ (nUQConstructorName = nDecl ⇔ F) ∧
  (nUQConstructorName = nDconstructor ⇔ F) ∧ (nUQConstructorName = nDType ⇔ F) ∧
  (nUQConstructorName = nConstructorName ⇔ F) ∧ (nUQConstructorName = nCompOps ⇔ F) ∧
  (nUQConstructorName = nAndFDecls ⇔ F) ∧ (nUQConstructorName = nAddOps ⇔ F) ∧ (nTyvarN = nUQConstructorName ⇔ F) ∧
  (nTypeName = nUQConstructorName ⇔ F) ∧ (nTypeList2 = nUQConstructorName ⇔ F) ∧ (nTypeList1 = nUQConstructorName ⇔ F) ∧
  (nTypeDec = nUQConstructorName ⇔ F) ∧ (nTypeAbbrevDec = nUQConstructorName ⇔ F) ∧ (nType = nUQConstructorName ⇔ F) ∧
  (nTyVarList = nUQConstructorName ⇔ F) ∧ (nTyOp = nUQConstructorName ⇔ F) ∧ (nTopLevelDecs = nUQConstructorName ⇔ F) ∧
  (nTbaseList = nUQConstructorName ⇔ F) ∧ (nTbase = nUQConstructorName ⇔ F) ∧ (nStructure = nUQConstructorName ⇔ F) ∧
  (nStructName = nUQConstructorName ⇔ F) ∧ (nSpecLineList = nUQConstructorName ⇔ F) ∧
  (nSpecLine = nUQConstructorName ⇔ F) ∧ (nSignatureValue = nUQConstructorName ⇔ F) ∧
  (nRelOps = nUQConstructorName ⇔ F) ∧ (nPtuple = nUQConstructorName ⇔ F) ∧ (nPcons = nUQConstructorName ⇔ F) ∧
  (nPbaseList1 = nUQConstructorName ⇔ F) ∧ (nPbase = nUQConstructorName ⇔ F) ∧ (nPatternList = nUQConstructorName ⇔ F) ∧
  (nPattern = nUQConstructorName ⇔ F) ∧ (nPas = nUQConstructorName ⇔ F) ∧ (nPapp = nUQConstructorName ⇔ F) ∧
  (nPType = nUQConstructorName ⇔ F) ∧ (nPTbase = nUQConstructorName ⇔ F) ∧ (nPEsfx = nUQConstructorName ⇔ F) ∧
  (nPEs = nUQConstructorName ⇔ F) ∧ (nPE = nUQConstructorName ⇔ F) ∧ (nPConApp = nUQConstructorName ⇔ F) ∧
  (nOptionalSignatureAscription = nUQConstructorName ⇔ F) ∧ (nOptTypEqn = nUQConstructorName ⇔ F) ∧
  (nOpID = nUQConstructorName ⇔ F) ∧ (nNonETopLevelDecs = nUQConstructorName ⇔ F) ∧
  (nMultOps = nUQConstructorName ⇔ F) ∧ (nModPath = nUQConstructorName ⇔ F) ∧ (nListOps = nUQConstructorName ⇔ F) ∧
  (nLetDecs = nUQConstructorName ⇔ F) ∧ (nLetDec = nUQConstructorName ⇔ F) ∧ (nFQV = nUQConstructorName ⇔ F) ∧
  (nFDecl = nUQConstructorName ⇔ F) ∧ (nEtyped = nUQConstructorName ⇔ F) ∧ (nEtuple = nUQConstructorName ⇔ F) ∧
  (nEseq = nUQConstructorName ⇔ F) ∧ (nErel = nUQConstructorName ⇔ F) ∧ (nEmult = nUQConstructorName ⇔ F) ∧
  (nElogicOR = nUQConstructorName ⇔ F) ∧ (nElogicAND = nUQConstructorName ⇔ F) ∧ (nEliteral = nUQConstructorName ⇔ F) ∧
  (nElistop = nUQConstructorName ⇔ F) ∧ (nElist2 = nUQConstructorName ⇔ F) ∧ (nElist1 = nUQConstructorName ⇔ F) ∧
  (nEhandle = nUQConstructorName ⇔ F) ∧ (nEcomp = nUQConstructorName ⇔ F) ∧ (nEbefore = nUQConstructorName ⇔ F) ∧
  (nEbase = nUQConstructorName ⇔ F) ∧ (nEapp = nUQConstructorName ⇔ F) ∧ (nEadd = nUQConstructorName ⇔ F) ∧
  (nE = nUQConstructorName ⇔ F) ∧ (nDtypeDecls = nUQConstructorName ⇔ F) ∧ (nDtypeDecl = nUQConstructorName ⇔ F) ∧
  (nDtypeCons = nUQConstructorName ⇔ F) ∧ (nDecls = nUQConstructorName ⇔ F) ∧ (nDecl = nUQConstructorName ⇔ F) ∧
  (nDconstructor = nUQConstructorName ⇔ F) ∧ (nDType = nUQConstructorName ⇔ F) ∧
  (nConstructorName = nUQConstructorName ⇔ F) ∧ (nCompOps = nUQConstructorName ⇔ F) ∧
  (nAndFDecls = nUQConstructorName ⇔ F) ∧ (nAddOps = nUQConstructorName ⇔ F) ∧ (nTyvarN = nTypeName ⇔ F) ∧
  (nTyvarN = nTypeList2 ⇔ F) ∧ (nTyvarN = nTypeList1 ⇔ F) ∧ (nTyvarN = nTypeDec ⇔ F) ∧ (nTyvarN = nTypeAbbrevDec ⇔ F) ∧
  (nTyvarN = nType ⇔ F) ∧ (nTyvarN = nTyVarList ⇔ F) ∧ (nTyvarN = nTyOp ⇔ F) ∧ (nTyvarN = nTopLevelDecs ⇔ F) ∧
  (nTyvarN = nTbaseList ⇔ F) ∧ (nTyvarN = nTbase ⇔ F) ∧ (nTyvarN = nStructure ⇔ F) ∧ (nTyvarN = nStructName ⇔ F) ∧
  (nTyvarN = nSpecLineList ⇔ F) ∧ (nTyvarN = nSpecLine ⇔ F) ∧ (nTyvarN = nSignatureValue ⇔ F) ∧
  (nTyvarN = nRelOps ⇔ F) ∧ (nTyvarN = nPtuple ⇔ F) ∧ (nTyvarN = nPcons ⇔ F) ∧ (nTyvarN = nPbaseList1 ⇔ F) ∧
  (nTyvarN = nPbase ⇔ F) ∧ (nTyvarN = nPatternList ⇔ F) ∧ (nTyvarN = nPattern ⇔ F) ∧ (nTyvarN = nPas ⇔ F) ∧
  (nTyvarN = nPapp ⇔ F) ∧ (nTyvarN = nPType ⇔ F) ∧ (nTyvarN = nPTbase ⇔ F) ∧ (nTyvarN = nPEsfx ⇔ F) ∧
  (nTyvarN = nPEs ⇔ F) ∧ (nTyvarN = nPE ⇔ F) ∧ (nTyvarN = nPConApp ⇔ F) ∧ (nTyvarN = nOptionalSignatureAscription ⇔ F) ∧
  (nTyvarN = nOptTypEqn ⇔ F) ∧ (nTyvarN = nOpID ⇔ F) ∧ (nTyvarN = nNonETopLevelDecs ⇔ F) ∧ (nTyvarN = nMultOps ⇔ F) ∧
  (nTyvarN = nModPath ⇔ F) ∧ (nTyvarN = nListOps ⇔ F) ∧ (nTyvarN = nLetDecs ⇔ F) ∧ (nTyvarN = nLetDec ⇔ F) ∧
  (nTyvarN = nFQV ⇔ F) ∧ (nTyvarN = nFDecl ⇔ F) ∧ (nTyvarN = nEtyped ⇔ F) ∧ (nTyvarN = nEtuple ⇔ F) ∧
  (nTyvarN = nEseq ⇔ F) ∧ (nTyvarN = nErel ⇔ F) ∧ (nTyvarN = nEmult ⇔ F) ∧ (nTyvarN = nElogicOR ⇔ F) ∧
  (nTyvarN = nElogicAND ⇔ F) ∧ (nTyvarN = nEliteral ⇔ F) ∧ (nTyvarN = nElistop ⇔ F) ∧ (nTyvarN = nElist2 ⇔ F) ∧
  (nTyvarN = nElist1 ⇔ F) ∧ (nTyvarN = nEhandle ⇔ F) ∧ (nTyvarN = nEcomp ⇔ F) ∧ (nTyvarN = nEbefore ⇔ F) ∧
  (nTyvarN = nEbase ⇔ F) ∧ (nTyvarN = nEapp ⇔ F) ∧ (nTyvarN = nEadd ⇔ F) ∧ (nTyvarN = nE ⇔ F) ∧
  (nTyvarN = nDtypeDecls ⇔ F) ∧ (nTyvarN = nDtypeDecl ⇔ F) ∧ (nTyvarN = nDtypeCons ⇔ F) ∧ (nTyvarN = nDecls ⇔ F) ∧
  (nTyvarN = nDecl ⇔ F) ∧ (nTyvarN = nDconstructor ⇔ F) ∧ (nTyvarN = nDType ⇔ F) ∧ (nTyvarN = nConstructorName ⇔ F) ∧
  (nTyvarN = nCompOps ⇔ F) ∧ (nTyvarN = nAndFDecls ⇔ F) ∧ (nTyvarN = nAddOps ⇔ F) ∧ (nTypeName = nTyvarN ⇔ F) ∧
  (nTypeList2 = nTyvarN ⇔ F) ∧ (nTypeList1 = nTyvarN ⇔ F) ∧ (nTypeDec = nTyvarN ⇔ F) ∧ (nTypeAbbrevDec = nTyvarN ⇔ F) ∧
  (nType = nTyvarN ⇔ F) ∧ (nTyVarList = nTyvarN ⇔ F) ∧ (nTyOp = nTyvarN ⇔ F) ∧ (nTopLevelDecs = nTyvarN ⇔ F) ∧
  (nTbaseList = nTyvarN ⇔ F) ∧ (nTbase = nTyvarN ⇔ F) ∧ (nStructure = nTyvarN ⇔ F) ∧ (nStructName = nTyvarN ⇔ F) ∧
  (nSpecLineList = nTyvarN ⇔ F) ∧ (nSpecLine = nTyvarN ⇔ F) ∧ (nSignatureValue = nTyvarN ⇔ F) ∧
  (nRelOps = nTyvarN ⇔ F) ∧ (nPtuple = nTyvarN ⇔ F) ∧ (nPcons = nTyvarN ⇔ F) ∧ (nPbaseList1 = nTyvarN ⇔ F) ∧
  (nPbase = nTyvarN ⇔ F) ∧ (nPatternList = nTyvarN ⇔ F) ∧ (nPattern = nTyvarN ⇔ F) ∧ (nPas = nTyvarN ⇔ F) ∧
  (nPapp = nTyvarN ⇔ F) ∧ (nPType = nTyvarN ⇔ F) ∧ (nPTbase = nTyvarN ⇔ F) ∧ (nPEsfx = nTyvarN ⇔ F) ∧
  (nPEs = nTyvarN ⇔ F) ∧ (nPE = nTyvarN ⇔ F) ∧ (nPConApp = nTyvarN ⇔ F) ∧ (nOptionalSignatureAscription = nTyvarN ⇔ F) ∧
  (nOptTypEqn = nTyvarN ⇔ F) ∧ (nOpID = nTyvarN ⇔ F) ∧ (nNonETopLevelDecs = nTyvarN ⇔ F) ∧ (nMultOps = nTyvarN ⇔ F) ∧
  (nModPath = nTyvarN ⇔ F) ∧ (nListOps = nTyvarN ⇔ F) ∧ (nLetDecs = nTyvarN ⇔ F) ∧ (nLetDec = nTyvarN ⇔ F) ∧
  (nFQV = nTyvarN ⇔ F) ∧ (nFDecl = nTyvarN ⇔ F) ∧ (nEtyped = nTyvarN ⇔ F) ∧ (nEtuple = nTyvarN ⇔ F) ∧
  (nEseq = nTyvarN ⇔ F) ∧ (nErel = nTyvarN ⇔ F) ∧ (nEmult = nTyvarN ⇔ F) ∧ (nElogicOR = nTyvarN ⇔ F) ∧
  (nElogicAND = nTyvarN ⇔ F) ∧ (nEliteral = nTyvarN ⇔ F) ∧ (nElistop = nTyvarN ⇔ F) ∧ (nElist2 = nTyvarN ⇔ F) ∧
  (nElist1 = nTyvarN ⇔ F) ∧ (nEhandle = nTyvarN ⇔ F) ∧ (nEcomp = nTyvarN ⇔ F) ∧ (nEbefore = nTyvarN ⇔ F) ∧
  (nEbase = nTyvarN ⇔ F) ∧ (nEapp = nTyvarN ⇔ F) ∧ (nEadd = nTyvarN ⇔ F) ∧ (nE = nTyvarN ⇔ F) ∧
  (nDtypeDecls = nTyvarN ⇔ F) ∧ (nDtypeDecl = nTyvarN ⇔ F) ∧ (nDtypeCons = nTyvarN ⇔ F) ∧ (nDecls = nTyvarN ⇔ F) ∧
  (nDecl = nTyvarN ⇔ F) ∧ (nDconstructor = nTyvarN ⇔ F) ∧ (nDType = nTyvarN ⇔ F) ∧ (nConstructorName = nTyvarN ⇔ F) ∧
  (nCompOps = nTyvarN ⇔ F) ∧ (nAndFDecls = nTyvarN ⇔ F) ∧ (nAddOps = nTyvarN ⇔ F) ∧ (nTypeName = nTypeList2 ⇔ F) ∧
  (nTypeName = nTypeList1 ⇔ F) ∧ (nTypeName = nTypeDec ⇔ F) ∧ (nTypeName = nTypeAbbrevDec ⇔ F) ∧
  (nTypeName = nType ⇔ F) ∧ (nTypeName = nTyVarList ⇔ F) ∧ (nTypeName = nTyOp ⇔ F) ∧ (nTypeName = nTopLevelDecs ⇔ F) ∧
  (nTypeName = nTbaseList ⇔ F) ∧ (nTypeName = nTbase ⇔ F) ∧ (nTypeName = nStructure ⇔ F) ∧
  (nTypeName = nStructName ⇔ F) ∧ (nTypeName = nSpecLineList ⇔ F) ∧ (nTypeName = nSpecLine ⇔ F) ∧
  (nTypeName = nSignatureValue ⇔ F) ∧ (nTypeName = nRelOps ⇔ F) ∧ (nTypeName = nPtuple ⇔ F) ∧ (nTypeName = nPcons ⇔ F) ∧
  (nTypeName = nPbaseList1 ⇔ F) ∧ (nTypeName = nPbase ⇔ F) ∧ (nTypeName = nPatternList ⇔ F) ∧
  (nTypeName = nPattern ⇔ F) ∧ (nTypeName = nPas ⇔ F) ∧ (nTypeName = nPapp ⇔ F) ∧ (nTypeName = nPType ⇔ F) ∧
  (nTypeName = nPTbase ⇔ F) ∧ (nTypeName = nPEsfx ⇔ F) ∧ (nTypeName = nPEs ⇔ F) ∧ (nTypeName = nPE ⇔ F) ∧
  (nTypeName = nPConApp ⇔ F) ∧ (nTypeName = nOptionalSignatureAscription ⇔ F) ∧ (nTypeName = nOptTypEqn ⇔ F) ∧
  (nTypeName = nOpID ⇔ F) ∧ (nTypeName = nNonETopLevelDecs ⇔ F) ∧ (nTypeName = nMultOps ⇔ F) ∧
  (nTypeName = nModPath ⇔ F) ∧ (nTypeName = nListOps ⇔ F) ∧ (nTypeName = nLetDecs ⇔ F) ∧ (nTypeName = nLetDec ⇔ F) ∧
  (nTypeName = nFQV ⇔ F) ∧ (nTypeName = nFDecl ⇔ F) ∧ (nTypeName = nEtyped ⇔ F) ∧ (nTypeName = nEtuple ⇔ F) ∧
  (nTypeName = nEseq ⇔ F) ∧ (nTypeName = nErel ⇔ F) ∧ (nTypeName = nEmult ⇔ F) ∧ (nTypeName = nElogicOR ⇔ F) ∧
  (nTypeName = nElogicAND ⇔ F) ∧ (nTypeName = nEliteral ⇔ F) ∧ (nTypeName = nElistop ⇔ F) ∧ (nTypeName = nElist2 ⇔ F) ∧
  (nTypeName = nElist1 ⇔ F) ∧ (nTypeName = nEhandle ⇔ F) ∧ (nTypeName = nEcomp ⇔ F) ∧ (nTypeName = nEbefore ⇔ F) ∧
  (nTypeName = nEbase ⇔ F) ∧ (nTypeName = nEapp ⇔ F) ∧ (nTypeName = nEadd ⇔ F) ∧ (nTypeName = nE ⇔ F) ∧
  (nTypeName = nDtypeDecls ⇔ F) ∧ (nTypeName = nDtypeDecl ⇔ F) ∧ (nTypeName = nDtypeCons ⇔ F) ∧
  (nTypeName = nDecls ⇔ F) ∧ (nTypeName = nDecl ⇔ F) ∧ (nTypeName = nDconstructor ⇔ F) ∧ (nTypeName = nDType ⇔ F) ∧
  (nTypeName = nConstructorName ⇔ F) ∧ (nTypeName = nCompOps ⇔ F) ∧ (nTypeName = nAndFDecls ⇔ F) ∧
  (nTypeName = nAddOps ⇔ F) ∧ (nTypeList2 = nTypeName ⇔ F) ∧ (nTypeList1 = nTypeName ⇔ F) ∧ (nTypeDec = nTypeName ⇔ F) ∧
  (nTypeAbbrevDec = nTypeName ⇔ F) ∧ (nType = nTypeName ⇔ F) ∧ (nTyVarList = nTypeName ⇔ F) ∧ (nTyOp = nTypeName ⇔ F) ∧
  (nTopLevelDecs = nTypeName ⇔ F) ∧ (nTbaseList = nTypeName ⇔ F) ∧ (nTbase = nTypeName ⇔ F) ∧
  (nStructure = nTypeName ⇔ F) ∧ (nStructName = nTypeName ⇔ F) ∧ (nSpecLineList = nTypeName ⇔ F) ∧
  (nSpecLine = nTypeName ⇔ F) ∧ (nSignatureValue = nTypeName ⇔ F) ∧ (nRelOps = nTypeName ⇔ F) ∧
  (nPtuple = nTypeName ⇔ F) ∧ (nPcons = nTypeName ⇔ F) ∧ (nPbaseList1 = nTypeName ⇔ F) ∧ (nPbase = nTypeName ⇔ F) ∧
  (nPatternList = nTypeName ⇔ F) ∧ (nPattern = nTypeName ⇔ F) ∧ (nPas = nTypeName ⇔ F) ∧ (nPapp = nTypeName ⇔ F) ∧
  (nPType = nTypeName ⇔ F) ∧ (nPTbase = nTypeName ⇔ F) ∧ (nPEsfx = nTypeName ⇔ F) ∧ (nPEs = nTypeName ⇔ F) ∧
  (nPE = nTypeName ⇔ F) ∧ (nPConApp = nTypeName ⇔ F) ∧ (nOptionalSignatureAscription = nTypeName ⇔ F) ∧
  (nOptTypEqn = nTypeName ⇔ F) ∧ (nOpID = nTypeName ⇔ F) ∧ (nNonETopLevelDecs = nTypeName ⇔ F) ∧
  (nMultOps = nTypeName ⇔ F) ∧ (nModPath = nTypeName ⇔ F) ∧ (nListOps = nTypeName ⇔ F) ∧ (nLetDecs = nTypeName ⇔ F) ∧
  (nLetDec = nTypeName ⇔ F) ∧ (nFQV = nTypeName ⇔ F) ∧ (nFDecl = nTypeName ⇔ F) ∧ (nEtyped = nTypeName ⇔ F) ∧
  (nEtuple = nTypeName ⇔ F) ∧ (nEseq = nTypeName ⇔ F) ∧ (nErel = nTypeName ⇔ F) ∧ (nEmult = nTypeName ⇔ F) ∧
  (nElogicOR = nTypeName ⇔ F) ∧ (nElogicAND = nTypeName ⇔ F) ∧ (nEliteral = nTypeName ⇔ F) ∧
  (nElistop = nTypeName ⇔ F) ∧ (nElist2 = nTypeName ⇔ F) ∧ (nElist1 = nTypeName ⇔ F) ∧ (nEhandle = nTypeName ⇔ F) ∧
  (nEcomp = nTypeName ⇔ F) ∧ (nEbefore = nTypeName ⇔ F) ∧ (nEbase = nTypeName ⇔ F) ∧ (nEapp = nTypeName ⇔ F) ∧
  (nEadd = nTypeName ⇔ F) ∧ (nE = nTypeName ⇔ F) ∧ (nDtypeDecls = nTypeName ⇔ F) ∧ (nDtypeDecl = nTypeName ⇔ F) ∧
  (nDtypeCons = nTypeName ⇔ F) ∧ (nDecls = nTypeName ⇔ F) ∧ (nDecl = nTypeName ⇔ F) ∧ (nDconstructor = nTypeName ⇔ F) ∧
  (nDType = nTypeName ⇔ F) ∧ (nConstructorName = nTypeName ⇔ F) ∧ (nCompOps = nTypeName ⇔ F) ∧
  (nAndFDecls = nTypeName ⇔ F) ∧ (nAddOps = nTypeName ⇔ F) ∧ (nTypeList2 = nTypeList1 ⇔ F) ∧
  (nTypeList2 = nTypeDec ⇔ F) ∧ (nTypeList2 = nTypeAbbrevDec ⇔ F) ∧ (nTypeList2 = nType ⇔ F) ∧
  (nTypeList2 = nTyVarList ⇔ F) ∧ (nTypeList2 = nTyOp ⇔ F) ∧ (nTypeList2 = nTopLevelDecs ⇔ F) ∧
  (nTypeList2 = nTbaseList ⇔ F) ∧ (nTypeList2 = nTbase ⇔ F) ∧ (nTypeList2 = nStructure ⇔ F) ∧
  (nTypeList2 = nStructName ⇔ F) ∧ (nTypeList2 = nSpecLineList ⇔ F) ∧ (nTypeList2 = nSpecLine ⇔ F) ∧
  (nTypeList2 = nSignatureValue ⇔ F) ∧ (nTypeList2 = nRelOps ⇔ F) ∧ (nTypeList2 = nPtuple ⇔ F) ∧
  (nTypeList2 = nPcons ⇔ F) ∧ (nTypeList2 = nPbaseList1 ⇔ F) ∧ (nTypeList2 = nPbase ⇔ F) ∧
  (nTypeList2 = nPatternList ⇔ F) ∧ (nTypeList2 = nPattern ⇔ F) ∧ (nTypeList2 = nPas ⇔ F) ∧ (nTypeList2 = nPapp ⇔ F) ∧
  (nTypeList2 = nPType ⇔ F) ∧ (nTypeList2 = nPTbase ⇔ F) ∧ (nTypeList2 = nPEsfx ⇔ F) ∧ (nTypeList2 = nPEs ⇔ F) ∧
  (nTypeList2 = nPE ⇔ F) ∧ (nTypeList2 = nPConApp ⇔ F) ∧ (nTypeList2 = nOptionalSignatureAscription ⇔ F) ∧
  (nTypeList2 = nOptTypEqn ⇔ F) ∧ (nTypeList2 = nOpID ⇔ F) ∧ (nTypeList2 = nNonETopLevelDecs ⇔ F) ∧
  (nTypeList2 = nMultOps ⇔ F) ∧ (nTypeList2 = nModPath ⇔ F) ∧ (nTypeList2 = nListOps ⇔ F) ∧
  (nTypeList2 = nLetDecs ⇔ F) ∧ (nTypeList2 = nLetDec ⇔ F) ∧ (nTypeList2 = nFQV ⇔ F) ∧ (nTypeList2 = nFDecl ⇔ F) ∧
  (nTypeList2 = nEtyped ⇔ F) ∧ (nTypeList2 = nEtuple ⇔ F) ∧ (nTypeList2 = nEseq ⇔ F) ∧ (nTypeList2 = nErel ⇔ F) ∧
  (nTypeList2 = nEmult ⇔ F) ∧ (nTypeList2 = nElogicOR ⇔ F) ∧ (nTypeList2 = nElogicAND ⇔ F) ∧
  (nTypeList2 = nEliteral ⇔ F) ∧ (nTypeList2 = nElistop ⇔ F) ∧ (nTypeList2 = nElist2 ⇔ F) ∧ (nTypeList2 = nElist1 ⇔ F) ∧
  (nTypeList2 = nEhandle ⇔ F) ∧ (nTypeList2 = nEcomp ⇔ F) ∧ (nTypeList2 = nEbefore ⇔ F) ∧ (nTypeList2 = nEbase ⇔ F) ∧
  (nTypeList2 = nEapp ⇔ F) ∧ (nTypeList2 = nEadd ⇔ F) ∧ (nTypeList2 = nE ⇔ F) ∧ (nTypeList2 = nDtypeDecls ⇔ F) ∧
  (nTypeList2 = nDtypeDecl ⇔ F) ∧ (nTypeList2 = nDtypeCons ⇔ F) ∧ (nTypeList2 = nDecls ⇔ F) ∧ (nTypeList2 = nDecl ⇔ F) ∧
  (nTypeList2 = nDconstructor ⇔ F) ∧ (nTypeList2 = nDType ⇔ F) ∧ (nTypeList2 = nConstructorName ⇔ F) ∧
  (nTypeList2 = nCompOps ⇔ F) ∧ (nTypeList2 = nAndFDecls ⇔ F) ∧ (nTypeList2 = nAddOps ⇔ F) ∧
  (nTypeList1 = nTypeList2 ⇔ F) ∧ (nTypeDec = nTypeList2 ⇔ F) ∧ (nTypeAbbrevDec = nTypeList2 ⇔ F) ∧
  (nType = nTypeList2 ⇔ F) ∧ (nTyVarList = nTypeList2 ⇔ F) ∧ (nTyOp = nTypeList2 ⇔ F) ∧
  (nTopLevelDecs = nTypeList2 ⇔ F) ∧ (nTbaseList = nTypeList2 ⇔ F) ∧ (nTbase = nTypeList2 ⇔ F) ∧
  (nStructure = nTypeList2 ⇔ F) ∧ (nStructName = nTypeList2 ⇔ F) ∧ (nSpecLineList = nTypeList2 ⇔ F) ∧
  (nSpecLine = nTypeList2 ⇔ F) ∧ (nSignatureValue = nTypeList2 ⇔ F) ∧ (nRelOps = nTypeList2 ⇔ F) ∧
  (nPtuple = nTypeList2 ⇔ F) ∧ (nPcons = nTypeList2 ⇔ F) ∧ (nPbaseList1 = nTypeList2 ⇔ F) ∧ (nPbase = nTypeList2 ⇔ F) ∧
  (nPatternList = nTypeList2 ⇔ F) ∧ (nPattern = nTypeList2 ⇔ F) ∧ (nPas = nTypeList2 ⇔ F) ∧ (nPapp = nTypeList2 ⇔ F) ∧
  (nPType = nTypeList2 ⇔ F) ∧ (nPTbase = nTypeList2 ⇔ F) ∧ (nPEsfx = nTypeList2 ⇔ F) ∧ (nPEs = nTypeList2 ⇔ F) ∧
  (nPE = nTypeList2 ⇔ F) ∧ (nPConApp = nTypeList2 ⇔ F) ∧ (nOptionalSignatureAscription = nTypeList2 ⇔ F) ∧
  (nOptTypEqn = nTypeList2 ⇔ F) ∧ (nOpID = nTypeList2 ⇔ F) ∧ (nNonETopLevelDecs = nTypeList2 ⇔ F) ∧
  (nMultOps = nTypeList2 ⇔ F) ∧ (nModPath = nTypeList2 ⇔ F) ∧ (nListOps = nTypeList2 ⇔ F) ∧
  (nLetDecs = nTypeList2 ⇔ F) ∧ (nLetDec = nTypeList2 ⇔ F) ∧ (nFQV = nTypeList2 ⇔ F) ∧ (nFDecl = nTypeList2 ⇔ F) ∧
  (nEtyped = nTypeList2 ⇔ F) ∧ (nEtuple = nTypeList2 ⇔ F) ∧ (nEseq = nTypeList2 ⇔ F) ∧ (nErel = nTypeList2 ⇔ F) ∧
  (nEmult = nTypeList2 ⇔ F) ∧ (nElogicOR = nTypeList2 ⇔ F) ∧ (nElogicAND = nTypeList2 ⇔ F) ∧
  (nEliteral = nTypeList2 ⇔ F) ∧ (nElistop = nTypeList2 ⇔ F) ∧ (nElist2 = nTypeList2 ⇔ F) ∧ (nElist1 = nTypeList2 ⇔ F) ∧
  (nEhandle = nTypeList2 ⇔ F) ∧ (nEcomp = nTypeList2 ⇔ F) ∧ (nEbefore = nTypeList2 ⇔ F) ∧ (nEbase = nTypeList2 ⇔ F) ∧
  (nEapp = nTypeList2 ⇔ F) ∧ (nEadd = nTypeList2 ⇔ F) ∧ (nE = nTypeList2 ⇔ F) ∧ (nDtypeDecls = nTypeList2 ⇔ F) ∧
  (nDtypeDecl = nTypeList2 ⇔ F) ∧ (nDtypeCons = nTypeList2 ⇔ F) ∧ (nDecls = nTypeList2 ⇔ F) ∧ (nDecl = nTypeList2 ⇔ F) ∧
  (nDconstructor = nTypeList2 ⇔ F) ∧ (nDType = nTypeList2 ⇔ F) ∧ (nConstructorName = nTypeList2 ⇔ F) ∧
  (nCompOps = nTypeList2 ⇔ F) ∧ (nAndFDecls = nTypeList2 ⇔ F) ∧ (nAddOps = nTypeList2 ⇔ F) ∧
  (nTypeList1 = nTypeDec ⇔ F) ∧ (nTypeList1 = nTypeAbbrevDec ⇔ F) ∧ (nTypeList1 = nType ⇔ F) ∧
  (nTypeList1 = nTyVarList ⇔ F) ∧ (nTypeList1 = nTyOp ⇔ F) ∧ (nTypeList1 = nTopLevelDecs ⇔ F) ∧
  (nTypeList1 = nTbaseList ⇔ F) ∧ (nTypeList1 = nTbase ⇔ F) ∧ (nTypeList1 = nStructure ⇔ F) ∧
  (nTypeList1 = nStructName ⇔ F) ∧ (nTypeList1 = nSpecLineList ⇔ F) ∧ (nTypeList1 = nSpecLine ⇔ F) ∧
  (nTypeList1 = nSignatureValue ⇔ F) ∧ (nTypeList1 = nRelOps ⇔ F) ∧ (nTypeList1 = nPtuple ⇔ F) ∧
  (nTypeList1 = nPcons ⇔ F) ∧ (nTypeList1 = nPbaseList1 ⇔ F) ∧ (nTypeList1 = nPbase ⇔ F) ∧
  (nTypeList1 = nPatternList ⇔ F) ∧ (nTypeList1 = nPattern ⇔ F) ∧ (nTypeList1 = nPas ⇔ F) ∧ (nTypeList1 = nPapp ⇔ F) ∧
  (nTypeList1 = nPType ⇔ F) ∧ (nTypeList1 = nPTbase ⇔ F) ∧ (nTypeList1 = nPEsfx ⇔ F) ∧ (nTypeList1 = nPEs ⇔ F) ∧
  (nTypeList1 = nPE ⇔ F) ∧ (nTypeList1 = nPConApp ⇔ F) ∧ (nTypeList1 = nOptionalSignatureAscription ⇔ F) ∧
  (nTypeList1 = nOptTypEqn ⇔ F) ∧ (nTypeList1 = nOpID ⇔ F) ∧ (nTypeList1 = nNonETopLevelDecs ⇔ F) ∧
  (nTypeList1 = nMultOps ⇔ F) ∧ (nTypeList1 = nModPath ⇔ F) ∧ (nTypeList1 = nListOps ⇔ F) ∧
  (nTypeList1 = nLetDecs ⇔ F) ∧ (nTypeList1 = nLetDec ⇔ F) ∧ (nTypeList1 = nFQV ⇔ F) ∧ (nTypeList1 = nFDecl ⇔ F) ∧
  (nTypeList1 = nEtyped ⇔ F) ∧ (nTypeList1 = nEtuple ⇔ F) ∧ (nTypeList1 = nEseq ⇔ F) ∧ (nTypeList1 = nErel ⇔ F) ∧
  (nTypeList1 = nEmult ⇔ F) ∧ (nTypeList1 = nElogicOR ⇔ F) ∧ (nTypeList1 = nElogicAND ⇔ F) ∧
  (nTypeList1 = nEliteral ⇔ F) ∧ (nTypeList1 = nElistop ⇔ F) ∧ (nTypeList1 = nElist2 ⇔ F) ∧ (nTypeList1 = nElist1 ⇔ F) ∧
  (nTypeList1 = nEhandle ⇔ F) ∧ (nTypeList1 = nEcomp ⇔ F) ∧ (nTypeList1 = nEbefore ⇔ F) ∧ (nTypeList1 = nEbase ⇔ F) ∧
  (nTypeList1 = nEapp ⇔ F) ∧ (nTypeList1 = nEadd ⇔ F) ∧ (nTypeList1 = nE ⇔ F) ∧ (nTypeList1 = nDtypeDecls ⇔ F) ∧
  (nTypeList1 = nDtypeDecl ⇔ F) ∧ (nTypeList1 = nDtypeCons ⇔ F) ∧ (nTypeList1 = nDecls ⇔ F) ∧ (nTypeList1 = nDecl ⇔ F) ∧
  (nTypeList1 = nDconstructor ⇔ F) ∧ (nTypeList1 = nDType ⇔ F) ∧ (nTypeList1 = nConstructorName ⇔ F) ∧
  (nTypeList1 = nCompOps ⇔ F) ∧ (nTypeList1 = nAndFDecls ⇔ F) ∧ (nTypeList1 = nAddOps ⇔ F) ∧
  (nTypeDec = nTypeList1 ⇔ F) ∧ (nTypeAbbrevDec = nTypeList1 ⇔ F) ∧ (nType = nTypeList1 ⇔ F) ∧
  (nTyVarList = nTypeList1 ⇔ F) ∧ (nTyOp = nTypeList1 ⇔ F) ∧ (nTopLevelDecs = nTypeList1 ⇔ F) ∧
  (nTbaseList = nTypeList1 ⇔ F) ∧ (nTbase = nTypeList1 ⇔ F) ∧ (nStructure = nTypeList1 ⇔ F) ∧
  (nStructName = nTypeList1 ⇔ F) ∧ (nSpecLineList = nTypeList1 ⇔ F) ∧ (nSpecLine = nTypeList1 ⇔ F) ∧
  (nSignatureValue = nTypeList1 ⇔ F) ∧ (nRelOps = nTypeList1 ⇔ F) ∧ (nPtuple = nTypeList1 ⇔ F) ∧
  (nPcons = nTypeList1 ⇔ F) ∧ (nPbaseList1 = nTypeList1 ⇔ F) ∧ (nPbase = nTypeList1 ⇔ F) ∧
  (nPatternList = nTypeList1 ⇔ F) ∧ (nPattern = nTypeList1 ⇔ F) ∧ (nPas = nTypeList1 ⇔ F) ∧ (nPapp = nTypeList1 ⇔ F) ∧
  (nPType = nTypeList1 ⇔ F) ∧ (nPTbase = nTypeList1 ⇔ F) ∧ (nPEsfx = nTypeList1 ⇔ F) ∧ (nPEs = nTypeList1 ⇔ F) ∧
  (nPE = nTypeList1 ⇔ F) ∧ (nPConApp = nTypeList1 ⇔ F) ∧ (nOptionalSignatureAscription = nTypeList1 ⇔ F) ∧
  (nOptTypEqn = nTypeList1 ⇔ F) ∧ (nOpID = nTypeList1 ⇔ F) ∧ (nNonETopLevelDecs = nTypeList1 ⇔ F) ∧
  (nMultOps = nTypeList1 ⇔ F) ∧ (nModPath = nTypeList1 ⇔ F) ∧ (nListOps = nTypeList1 ⇔ F) ∧
  (nLetDecs = nTypeList1 ⇔ F) ∧ (nLetDec = nTypeList1 ⇔ F) ∧ (nFQV = nTypeList1 ⇔ F) ∧ (nFDecl = nTypeList1 ⇔ F) ∧
  (nEtyped = nTypeList1 ⇔ F) ∧ (nEtuple = nTypeList1 ⇔ F) ∧ (nEseq = nTypeList1 ⇔ F) ∧ (nErel = nTypeList1 ⇔ F) ∧
  (nEmult = nTypeList1 ⇔ F) ∧ (nElogicOR = nTypeList1 ⇔ F) ∧ (nElogicAND = nTypeList1 ⇔ F) ∧
  (nEliteral = nTypeList1 ⇔ F) ∧ (nElistop = nTypeList1 ⇔ F) ∧ (nElist2 = nTypeList1 ⇔ F) ∧ (nElist1 = nTypeList1 ⇔ F) ∧
  (nEhandle = nTypeList1 ⇔ F) ∧ (nEcomp = nTypeList1 ⇔ F) ∧ (nEbefore = nTypeList1 ⇔ F) ∧ (nEbase = nTypeList1 ⇔ F) ∧
  (nEapp = nTypeList1 ⇔ F) ∧ (nEadd = nTypeList1 ⇔ F) ∧ (nE = nTypeList1 ⇔ F) ∧ (nDtypeDecls = nTypeList1 ⇔ F) ∧
  (nDtypeDecl = nTypeList1 ⇔ F) ∧ (nDtypeCons = nTypeList1 ⇔ F) ∧ (nDecls = nTypeList1 ⇔ F) ∧ (nDecl = nTypeList1 ⇔ F) ∧
  (nDconstructor = nTypeList1 ⇔ F) ∧ (nDType = nTypeList1 ⇔ F) ∧ (nConstructorName = nTypeList1 ⇔ F) ∧
  (nCompOps = nTypeList1 ⇔ F) ∧ (nAndFDecls = nTypeList1 ⇔ F) ∧ (nAddOps = nTypeList1 ⇔ F) ∧
  (nTypeDec = nTypeAbbrevDec ⇔ F) ∧ (nTypeDec = nType ⇔ F) ∧ (nTypeDec = nTyVarList ⇔ F) ∧ (nTypeDec = nTyOp ⇔ F) ∧
  (nTypeDec = nTopLevelDecs ⇔ F) ∧ (nTypeDec = nTbaseList ⇔ F) ∧ (nTypeDec = nTbase ⇔ F) ∧ (nTypeDec = nStructure ⇔ F) ∧
  (nTypeDec = nStructName ⇔ F) ∧ (nTypeDec = nSpecLineList ⇔ F) ∧ (nTypeDec = nSpecLine ⇔ F) ∧
  (nTypeDec = nSignatureValue ⇔ F) ∧ (nTypeDec = nRelOps ⇔ F) ∧ (nTypeDec = nPtuple ⇔ F) ∧ (nTypeDec = nPcons ⇔ F) ∧
  (nTypeDec = nPbaseList1 ⇔ F) ∧ (nTypeDec = nPbase ⇔ F) ∧ (nTypeDec = nPatternList ⇔ F) ∧ (nTypeDec = nPattern ⇔ F) ∧
  (nTypeDec = nPas ⇔ F) ∧ (nTypeDec = nPapp ⇔ F) ∧ (nTypeDec = nPType ⇔ F) ∧ (nTypeDec = nPTbase ⇔ F) ∧
  (nTypeDec = nPEsfx ⇔ F) ∧ (nTypeDec = nPEs ⇔ F) ∧ (nTypeDec = nPE ⇔ F) ∧ (nTypeDec = nPConApp ⇔ F) ∧
  (nTypeDec = nOptionalSignatureAscription ⇔ F) ∧ (nTypeDec = nOptTypEqn ⇔ F) ∧ (nTypeDec = nOpID ⇔ F) ∧
  (nTypeDec = nNonETopLevelDecs ⇔ F) ∧ (nTypeDec = nMultOps ⇔ F) ∧ (nTypeDec = nModPath ⇔ F) ∧
  (nTypeDec = nListOps ⇔ F) ∧ (nTypeDec = nLetDecs ⇔ F) ∧ (nTypeDec = nLetDec ⇔ F) ∧ (nTypeDec = nFQV ⇔ F) ∧
  (nTypeDec = nFDecl ⇔ F) ∧ (nTypeDec = nEtyped ⇔ F) ∧ (nTypeDec = nEtuple ⇔ F) ∧ (nTypeDec = nEseq ⇔ F) ∧
  (nTypeDec = nErel ⇔ F) ∧ (nTypeDec = nEmult ⇔ F) ∧ (nTypeDec = nElogicOR ⇔ F) ∧ (nTypeDec = nElogicAND ⇔ F) ∧
  (nTypeDec = nEliteral ⇔ F) ∧ (nTypeDec = nElistop ⇔ F) ∧ (nTypeDec = nElist2 ⇔ F) ∧ (nTypeDec = nElist1 ⇔ F) ∧
  (nTypeDec = nEhandle ⇔ F) ∧ (nTypeDec = nEcomp ⇔ F) ∧ (nTypeDec = nEbefore ⇔ F) ∧ (nTypeDec = nEbase ⇔ F) ∧
  (nTypeDec = nEapp ⇔ F) ∧ (nTypeDec = nEadd ⇔ F) ∧ (nTypeDec = nE ⇔ F) ∧ (nTypeDec = nDtypeDecls ⇔ F) ∧
  (nTypeDec = nDtypeDecl ⇔ F) ∧ (nTypeDec = nDtypeCons ⇔ F) ∧ (nTypeDec = nDecls ⇔ F) ∧ (nTypeDec = nDecl ⇔ F) ∧
  (nTypeDec = nDconstructor ⇔ F) ∧ (nTypeDec = nDType ⇔ F) ∧ (nTypeDec = nConstructorName ⇔ F) ∧
  (nTypeDec = nCompOps ⇔ F) ∧ (nTypeDec = nAndFDecls ⇔ F) ∧ (nTypeDec = nAddOps ⇔ F) ∧ (nTypeAbbrevDec = nTypeDec ⇔ F) ∧
  (nType = nTypeDec ⇔ F) ∧ (nTyVarList = nTypeDec ⇔ F) ∧ (nTyOp = nTypeDec ⇔ F) ∧ (nTopLevelDecs = nTypeDec ⇔ F) ∧
  (nTbaseList = nTypeDec ⇔ F) ∧ (nTbase = nTypeDec ⇔ F) ∧ (nStructure = nTypeDec ⇔ F) ∧ (nStructName = nTypeDec ⇔ F) ∧
  (nSpecLineList = nTypeDec ⇔ F) ∧ (nSpecLine = nTypeDec ⇔ F) ∧ (nSignatureValue = nTypeDec ⇔ F) ∧
  (nRelOps = nTypeDec ⇔ F) ∧ (nPtuple = nTypeDec ⇔ F) ∧ (nPcons = nTypeDec ⇔ F) ∧ (nPbaseList1 = nTypeDec ⇔ F) ∧
  (nPbase = nTypeDec ⇔ F) ∧ (nPatternList = nTypeDec ⇔ F) ∧ (nPattern = nTypeDec ⇔ F) ∧ (nPas = nTypeDec ⇔ F) ∧
  (nPapp = nTypeDec ⇔ F) ∧ (nPType = nTypeDec ⇔ F) ∧ (nPTbase = nTypeDec ⇔ F) ∧ (nPEsfx = nTypeDec ⇔ F) ∧
  (nPEs = nTypeDec ⇔ F) ∧ (nPE = nTypeDec ⇔ F) ∧ (nPConApp = nTypeDec ⇔ F) ∧
  (nOptionalSignatureAscription = nTypeDec ⇔ F) ∧ (nOptTypEqn = nTypeDec ⇔ F) ∧ (nOpID = nTypeDec ⇔ F) ∧
  (nNonETopLevelDecs = nTypeDec ⇔ F) ∧ (nMultOps = nTypeDec ⇔ F) ∧ (nModPath = nTypeDec ⇔ F) ∧
  (nListOps = nTypeDec ⇔ F) ∧ (nLetDecs = nTypeDec ⇔ F) ∧ (nLetDec = nTypeDec ⇔ F) ∧ (nFQV = nTypeDec ⇔ F) ∧
  (nFDecl = nTypeDec ⇔ F) ∧ (nEtyped = nTypeDec ⇔ F) ∧ (nEtuple = nTypeDec ⇔ F) ∧ (nEseq = nTypeDec ⇔ F) ∧
  (nErel = nTypeDec ⇔ F) ∧ (nEmult = nTypeDec ⇔ F) ∧ (nElogicOR = nTypeDec ⇔ F) ∧ (nElogicAND = nTypeDec ⇔ F) ∧
  (nEliteral = nTypeDec ⇔ F) ∧ (nElistop = nTypeDec ⇔ F) ∧ (nElist2 = nTypeDec ⇔ F) ∧ (nElist1 = nTypeDec ⇔ F) ∧
  (nEhandle = nTypeDec ⇔ F) ∧ (nEcomp = nTypeDec ⇔ F) ∧ (nEbefore = nTypeDec ⇔ F) ∧ (nEbase = nTypeDec ⇔ F) ∧
  (nEapp = nTypeDec ⇔ F) ∧ (nEadd = nTypeDec ⇔ F) ∧ (nE = nTypeDec ⇔ F) ∧ (nDtypeDecls = nTypeDec ⇔ F) ∧
  (nDtypeDecl = nTypeDec ⇔ F) ∧ (nDtypeCons = nTypeDec ⇔ F) ∧ (nDecls = nTypeDec ⇔ F) ∧ (nDecl = nTypeDec ⇔ F) ∧
  (nDconstructor = nTypeDec ⇔ F) ∧ (nDType = nTypeDec ⇔ F) ∧ (nConstructorName = nTypeDec ⇔ F) ∧
  (nCompOps = nTypeDec ⇔ F) ∧ (nAndFDecls = nTypeDec ⇔ F) ∧ (nAddOps = nTypeDec ⇔ F) ∧ (nTypeAbbrevDec = nType ⇔ F) ∧
  (nTypeAbbrevDec = nTyVarList ⇔ F) ∧ (nTypeAbbrevDec = nTyOp ⇔ F) ∧ (nTypeAbbrevDec = nTopLevelDecs ⇔ F) ∧
  (nTypeAbbrevDec = nTbaseList ⇔ F) ∧ (nTypeAbbrevDec = nTbase ⇔ F) ∧ (nTypeAbbrevDec = nStructure ⇔ F) ∧
  (nTypeAbbrevDec = nStructName ⇔ F) ∧ (nTypeAbbrevDec = nSpecLineList ⇔ F) ∧ (nTypeAbbrevDec = nSpecLine ⇔ F) ∧
  (nTypeAbbrevDec = nSignatureValue ⇔ F) ∧ (nTypeAbbrevDec = nRelOps ⇔ F) ∧ (nTypeAbbrevDec = nPtuple ⇔ F) ∧
  (nTypeAbbrevDec = nPcons ⇔ F) ∧ (nTypeAbbrevDec = nPbaseList1 ⇔ F) ∧ (nTypeAbbrevDec = nPbase ⇔ F) ∧
  (nTypeAbbrevDec = nPatternList ⇔ F) ∧ (nTypeAbbrevDec = nPattern ⇔ F) ∧ (nTypeAbbrevDec = nPas ⇔ F) ∧
  (nTypeAbbrevDec = nPapp ⇔ F) ∧ (nTypeAbbrevDec = nPType ⇔ F) ∧ (nTypeAbbrevDec = nPTbase ⇔ F) ∧
  (nTypeAbbrevDec = nPEsfx ⇔ F) ∧ (nTypeAbbrevDec = nPEs ⇔ F) ∧ (nTypeAbbrevDec = nPE ⇔ F) ∧
  (nTypeAbbrevDec = nPConApp ⇔ F) ∧ (nTypeAbbrevDec = nOptionalSignatureAscription ⇔ F) ∧
  (nTypeAbbrevDec = nOptTypEqn ⇔ F) ∧ (nTypeAbbrevDec = nOpID ⇔ F) ∧ (nTypeAbbrevDec = nNonETopLevelDecs ⇔ F) ∧
  (nTypeAbbrevDec = nMultOps ⇔ F) ∧ (nTypeAbbrevDec = nModPath ⇔ F) ∧ (nTypeAbbrevDec = nListOps ⇔ F) ∧
  (nTypeAbbrevDec = nLetDecs ⇔ F) ∧ (nTypeAbbrevDec = nLetDec ⇔ F) ∧ (nTypeAbbrevDec = nFQV ⇔ F) ∧
  (nTypeAbbrevDec = nFDecl ⇔ F) ∧ (nTypeAbbrevDec = nEtyped ⇔ F) ∧ (nTypeAbbrevDec = nEtuple ⇔ F) ∧
  (nTypeAbbrevDec = nEseq ⇔ F) ∧ (nTypeAbbrevDec = nErel ⇔ F) ∧ (nTypeAbbrevDec = nEmult ⇔ F) ∧
  (nTypeAbbrevDec = nElogicOR ⇔ F) ∧ (nTypeAbbrevDec = nElogicAND ⇔ F) ∧ (nTypeAbbrevDec = nEliteral ⇔ F) ∧
  (nTypeAbbrevDec = nElistop ⇔ F) ∧ (nTypeAbbrevDec = nElist2 ⇔ F) ∧ (nTypeAbbrevDec = nElist1 ⇔ F) ∧
  (nTypeAbbrevDec = nEhandle ⇔ F) ∧ (nTypeAbbrevDec = nEcomp ⇔ F) ∧ (nTypeAbbrevDec = nEbefore ⇔ F) ∧
  (nTypeAbbrevDec = nEbase ⇔ F) ∧ (nTypeAbbrevDec = nEapp ⇔ F) ∧ (nTypeAbbrevDec = nEadd ⇔ F) ∧
  (nTypeAbbrevDec = nE ⇔ F) ∧ (nTypeAbbrevDec = nDtypeDecls ⇔ F) ∧ (nTypeAbbrevDec = nDtypeDecl ⇔ F) ∧
  (nTypeAbbrevDec = nDtypeCons ⇔ F) ∧ (nTypeAbbrevDec = nDecls ⇔ F) ∧ (nTypeAbbrevDec = nDecl ⇔ F) ∧
  (nTypeAbbrevDec = nDconstructor ⇔ F) ∧ (nTypeAbbrevDec = nDType ⇔ F) ∧ (nTypeAbbrevDec = nConstructorName ⇔ F) ∧
  (nTypeAbbrevDec = nCompOps ⇔ F) ∧ (nTypeAbbrevDec = nAndFDecls ⇔ F) ∧ (nTypeAbbrevDec = nAddOps ⇔ F) ∧
  (nType = nTypeAbbrevDec ⇔ F) ∧ (nTyVarList = nTypeAbbrevDec ⇔ F) ∧ (nTyOp = nTypeAbbrevDec ⇔ F) ∧
  (nTopLevelDecs = nTypeAbbrevDec ⇔ F) ∧ (nTbaseList = nTypeAbbrevDec ⇔ F) ∧ (nTbase = nTypeAbbrevDec ⇔ F) ∧
  (nStructure = nTypeAbbrevDec ⇔ F) ∧ (nStructName = nTypeAbbrevDec ⇔ F) ∧ (nSpecLineList = nTypeAbbrevDec ⇔ F) ∧
  (nSpecLine = nTypeAbbrevDec ⇔ F) ∧ (nSignatureValue = nTypeAbbrevDec ⇔ F) ∧ (nRelOps = nTypeAbbrevDec ⇔ F) ∧
  (nPtuple = nTypeAbbrevDec ⇔ F) ∧ (nPcons = nTypeAbbrevDec ⇔ F) ∧ (nPbaseList1 = nTypeAbbrevDec ⇔ F) ∧
  (nPbase = nTypeAbbrevDec ⇔ F) ∧ (nPatternList = nTypeAbbrevDec ⇔ F) ∧ (nPattern = nTypeAbbrevDec ⇔ F) ∧
  (nPas = nTypeAbbrevDec ⇔ F) ∧ (nPapp = nTypeAbbrevDec ⇔ F) ∧ (nPType = nTypeAbbrevDec ⇔ F) ∧
  (nPTbase = nTypeAbbrevDec ⇔ F) ∧ (nPEsfx = nTypeAbbrevDec ⇔ F) ∧ (nPEs = nTypeAbbrevDec ⇔ F) ∧
  (nPE = nTypeAbbrevDec ⇔ F) ∧ (nPConApp = nTypeAbbrevDec ⇔ F) ∧ (nOptionalSignatureAscription = nTypeAbbrevDec ⇔ F) ∧
  (nOptTypEqn = nTypeAbbrevDec ⇔ F) ∧ (nOpID = nTypeAbbrevDec ⇔ F) ∧ (nNonETopLevelDecs = nTypeAbbrevDec ⇔ F) ∧
  (nMultOps = nTypeAbbrevDec ⇔ F) ∧ (nModPath = nTypeAbbrevDec ⇔ F) ∧ (nListOps = nTypeAbbrevDec ⇔ F) ∧
  (nLetDecs = nTypeAbbrevDec ⇔ F) ∧ (nLetDec = nTypeAbbrevDec ⇔ F) ∧ (nFQV = nTypeAbbrevDec ⇔ F) ∧
  (nFDecl = nTypeAbbrevDec ⇔ F) ∧ (nEtyped = nTypeAbbrevDec ⇔ F) ∧ (nEtuple = nTypeAbbrevDec ⇔ F) ∧
  (nEseq = nTypeAbbrevDec ⇔ F) ∧ (nErel = nTypeAbbrevDec ⇔ F) ∧ (nEmult = nTypeAbbrevDec ⇔ F) ∧
  (nElogicOR = nTypeAbbrevDec ⇔ F) ∧ (nElogicAND = nTypeAbbrevDec ⇔ F) ∧ (nEliteral = nTypeAbbrevDec ⇔ F) ∧
  (nElistop = nTypeAbbrevDec ⇔ F) ∧ (nElist2 = nTypeAbbrevDec ⇔ F) ∧ (nElist1 = nTypeAbbrevDec ⇔ F) ∧
  (nEhandle = nTypeAbbrevDec ⇔ F) ∧ (nEcomp = nTypeAbbrevDec ⇔ F) ∧ (nEbefore = nTypeAbbrevDec ⇔ F) ∧
  (nEbase = nTypeAbbrevDec ⇔ F) ∧ (nEapp = nTypeAbbrevDec ⇔ F) ∧ (nEadd = nTypeAbbrevDec ⇔ F) ∧
  (nE = nTypeAbbrevDec ⇔ F) ∧ (nDtypeDecls = nTypeAbbrevDec ⇔ F) ∧ (nDtypeDecl = nTypeAbbrevDec ⇔ F) ∧
  (nDtypeCons = nTypeAbbrevDec ⇔ F) ∧ (nDecls = nTypeAbbrevDec ⇔ F) ∧ (nDecl = nTypeAbbrevDec ⇔ F) ∧
  (nDconstructor = nTypeAbbrevDec ⇔ F) ∧ (nDType = nTypeAbbrevDec ⇔ F) ∧ (nConstructorName = nTypeAbbrevDec ⇔ F) ∧
  (nCompOps = nTypeAbbrevDec ⇔ F) ∧ (nAndFDecls = nTypeAbbrevDec ⇔ F) ∧ (nAddOps = nTypeAbbrevDec ⇔ F) ∧
  (nType = nTyVarList ⇔ F) ∧ (nType = nTyOp ⇔ F) ∧ (nType = nTopLevelDecs ⇔ F) ∧ (nType = nTbaseList ⇔ F) ∧
  (nType = nTbase ⇔ F) ∧ (nType = nStructure ⇔ F) ∧ (nType = nStructName ⇔ F) ∧ (nType = nSpecLineList ⇔ F) ∧
  (nType = nSpecLine ⇔ F) ∧ (nType = nSignatureValue ⇔ F) ∧ (nType = nRelOps ⇔ F) ∧ (nType = nPtuple ⇔ F) ∧
  (nType = nPcons ⇔ F) ∧ (nType = nPbaseList1 ⇔ F) ∧ (nType = nPbase ⇔ F) ∧ (nType = nPatternList ⇔ F) ∧
  (nType = nPattern ⇔ F) ∧ (nType = nPas ⇔ F) ∧ (nType = nPapp ⇔ F) ∧ (nType = nPType ⇔ F) ∧ (nType = nPTbase ⇔ F) ∧
  (nType = nPEsfx ⇔ F) ∧ (nType = nPEs ⇔ F) ∧ (nType = nPE ⇔ F) ∧ (nType = nPConApp ⇔ F) ∧
  (nType = nOptionalSignatureAscription ⇔ F) ∧ (nType = nOptTypEqn ⇔ F) ∧ (nType = nOpID ⇔ F) ∧
  (nType = nNonETopLevelDecs ⇔ F) ∧ (nType = nMultOps ⇔ F) ∧ (nType = nModPath ⇔ F) ∧ (nType = nListOps ⇔ F) ∧
  (nType = nLetDecs ⇔ F) ∧ (nType = nLetDec ⇔ F) ∧ (nType = nFQV ⇔ F) ∧ (nType = nFDecl ⇔ F) ∧ (nType = nEtyped ⇔ F) ∧
  (nType = nEtuple ⇔ F) ∧ (nType = nEseq ⇔ F) ∧ (nType = nErel ⇔ F) ∧ (nType = nEmult ⇔ F) ∧ (nType = nElogicOR ⇔ F) ∧
  (nType = nElogicAND ⇔ F) ∧ (nType = nEliteral ⇔ F) ∧ (nType = nElistop ⇔ F) ∧ (nType = nElist2 ⇔ F) ∧
  (nType = nElist1 ⇔ F) ∧ (nType = nEhandle ⇔ F) ∧ (nType = nEcomp ⇔ F) ∧ (nType = nEbefore ⇔ F) ∧
  (nType = nEbase ⇔ F) ∧ (nType = nEapp ⇔ F) ∧ (nType = nEadd ⇔ F) ∧ (nType = nE ⇔ F) ∧ (nType = nDtypeDecls ⇔ F) ∧
  (nType = nDtypeDecl ⇔ F) ∧ (nType = nDtypeCons ⇔ F) ∧ (nType = nDecls ⇔ F) ∧ (nType = nDecl ⇔ F) ∧
  (nType = nDconstructor ⇔ F) ∧ (nType = nDType ⇔ F) ∧ (nType = nConstructorName ⇔ F) ∧ (nType = nCompOps ⇔ F) ∧
  (nType = nAndFDecls ⇔ F) ∧ (nType = nAddOps ⇔ F) ∧ (nTyVarList = nType ⇔ F) ∧ (nTyOp = nType ⇔ F) ∧
  (nTopLevelDecs = nType ⇔ F) ∧ (nTbaseList = nType ⇔ F) ∧ (nTbase = nType ⇔ F) ∧ (nStructure = nType ⇔ F) ∧
  (nStructName = nType ⇔ F) ∧ (nSpecLineList = nType ⇔ F) ∧ (nSpecLine = nType ⇔ F) ∧ (nSignatureValue = nType ⇔ F) ∧
  (nRelOps = nType ⇔ F) ∧ (nPtuple = nType ⇔ F) ∧ (nPcons = nType ⇔ F) ∧ (nPbaseList1 = nType ⇔ F) ∧
  (nPbase = nType ⇔ F) ∧ (nPatternList = nType ⇔ F) ∧ (nPattern = nType ⇔ F) ∧ (nPas = nType ⇔ F) ∧
  (nPapp = nType ⇔ F) ∧ (nPType = nType ⇔ F) ∧ (nPTbase = nType ⇔ F) ∧ (nPEsfx = nType ⇔ F) ∧ (nPEs = nType ⇔ F) ∧
  (nPE = nType ⇔ F) ∧ (nPConApp = nType ⇔ F) ∧ (nOptionalSignatureAscription = nType ⇔ F) ∧ (nOptTypEqn = nType ⇔ F) ∧
  (nOpID = nType ⇔ F) ∧ (nNonETopLevelDecs = nType ⇔ F) ∧ (nMultOps = nType ⇔ F) ∧ (nModPath = nType ⇔ F) ∧
  (nListOps = nType ⇔ F) ∧ (nLetDecs = nType ⇔ F) ∧ (nLetDec = nType ⇔ F) ∧ (nFQV = nType ⇔ F) ∧ (nFDecl = nType ⇔ F) ∧
  (nEtyped = nType ⇔ F) ∧ (nEtuple = nType ⇔ F) ∧ (nEseq = nType ⇔ F) ∧ (nErel = nType ⇔ F) ∧ (nEmult = nType ⇔ F) ∧
  (nElogicOR = nType ⇔ F) ∧ (nElogicAND = nType ⇔ F) ∧ (nEliteral = nType ⇔ F) ∧ (nElistop = nType ⇔ F) ∧
  (nElist2 = nType ⇔ F) ∧ (nElist1 = nType ⇔ F) ∧ (nEhandle = nType ⇔ F) ∧ (nEcomp = nType ⇔ F) ∧
  (nEbefore = nType ⇔ F) ∧ (nEbase = nType ⇔ F) ∧ (nEapp = nType ⇔ F) ∧ (nEadd = nType ⇔ F) ∧ (nE = nType ⇔ F) ∧
  (nDtypeDecls = nType ⇔ F) ∧ (nDtypeDecl = nType ⇔ F) ∧ (nDtypeCons = nType ⇔ F) ∧ (nDecls = nType ⇔ F) ∧
  (nDecl = nType ⇔ F) ∧ (nDconstructor = nType ⇔ F) ∧ (nDType = nType ⇔ F) ∧ (nConstructorName = nType ⇔ F) ∧
  (nCompOps = nType ⇔ F) ∧ (nAndFDecls = nType ⇔ F) ∧ (nAddOps = nType ⇔ F) ∧ (nTyVarList = nTyOp ⇔ F) ∧
  (nTyVarList = nTopLevelDecs ⇔ F) ∧ (nTyVarList = nTbaseList ⇔ F) ∧ (nTyVarList = nTbase ⇔ F) ∧
  (nTyVarList = nStructure ⇔ F) ∧ (nTyVarList = nStructName ⇔ F) ∧ (nTyVarList = nSpecLineList ⇔ F) ∧
  (nTyVarList = nSpecLine ⇔ F) ∧ (nTyVarList = nSignatureValue ⇔ F) ∧ (nTyVarList = nRelOps ⇔ F) ∧
  (nTyVarList = nPtuple ⇔ F) ∧ (nTyVarList = nPcons ⇔ F) ∧ (nTyVarList = nPbaseList1 ⇔ F) ∧ (nTyVarList = nPbase ⇔ F) ∧
  (nTyVarList = nPatternList ⇔ F) ∧ (nTyVarList = nPattern ⇔ F) ∧ (nTyVarList = nPas ⇔ F) ∧ (nTyVarList = nPapp ⇔ F) ∧
  (nTyVarList = nPType ⇔ F) ∧ (nTyVarList = nPTbase ⇔ F) ∧ (nTyVarList = nPEsfx ⇔ F) ∧ (nTyVarList = nPEs ⇔ F) ∧
  (nTyVarList = nPE ⇔ F) ∧ (nTyVarList = nPConApp ⇔ F) ∧ (nTyVarList = nOptionalSignatureAscription ⇔ F) ∧
  (nTyVarList = nOptTypEqn ⇔ F) ∧ (nTyVarList = nOpID ⇔ F) ∧ (nTyVarList = nNonETopLevelDecs ⇔ F) ∧
  (nTyVarList = nMultOps ⇔ F) ∧ (nTyVarList = nModPath ⇔ F) ∧ (nTyVarList = nListOps ⇔ F) ∧
  (nTyVarList = nLetDecs ⇔ F) ∧ (nTyVarList = nLetDec ⇔ F) ∧ (nTyVarList = nFQV ⇔ F) ∧ (nTyVarList = nFDecl ⇔ F) ∧
  (nTyVarList = nEtyped ⇔ F) ∧ (nTyVarList = nEtuple ⇔ F) ∧ (nTyVarList = nEseq ⇔ F) ∧ (nTyVarList = nErel ⇔ F) ∧
  (nTyVarList = nEmult ⇔ F) ∧ (nTyVarList = nElogicOR ⇔ F) ∧ (nTyVarList = nElogicAND ⇔ F) ∧
  (nTyVarList = nEliteral ⇔ F) ∧ (nTyVarList = nElistop ⇔ F) ∧ (nTyVarList = nElist2 ⇔ F) ∧ (nTyVarList = nElist1 ⇔ F) ∧
  (nTyVarList = nEhandle ⇔ F) ∧ (nTyVarList = nEcomp ⇔ F) ∧ (nTyVarList = nEbefore ⇔ F) ∧ (nTyVarList = nEbase ⇔ F) ∧
  (nTyVarList = nEapp ⇔ F) ∧ (nTyVarList = nEadd ⇔ F) ∧ (nTyVarList = nE ⇔ F) ∧ (nTyVarList = nDtypeDecls ⇔ F) ∧
  (nTyVarList = nDtypeDecl ⇔ F) ∧ (nTyVarList = nDtypeCons ⇔ F) ∧ (nTyVarList = nDecls ⇔ F) ∧ (nTyVarList = nDecl ⇔ F) ∧
  (nTyVarList = nDconstructor ⇔ F) ∧ (nTyVarList = nDType ⇔ F) ∧ (nTyVarList = nConstructorName ⇔ F) ∧
  (nTyVarList = nCompOps ⇔ F) ∧ (nTyVarList = nAndFDecls ⇔ F) ∧ (nTyVarList = nAddOps ⇔ F) ∧ (nTyOp = nTyVarList ⇔ F) ∧
  (nTopLevelDecs = nTyVarList ⇔ F) ∧ (nTbaseList = nTyVarList ⇔ F) ∧ (nTbase = nTyVarList ⇔ F) ∧
  (nStructure = nTyVarList ⇔ F) ∧ (nStructName = nTyVarList ⇔ F) ∧ (nSpecLineList = nTyVarList ⇔ F) ∧
  (nSpecLine = nTyVarList ⇔ F) ∧ (nSignatureValue = nTyVarList ⇔ F) ∧ (nRelOps = nTyVarList ⇔ F) ∧
  (nPtuple = nTyVarList ⇔ F) ∧ (nPcons = nTyVarList ⇔ F) ∧ (nPbaseList1 = nTyVarList ⇔ F) ∧ (nPbase = nTyVarList ⇔ F) ∧
  (nPatternList = nTyVarList ⇔ F) ∧ (nPattern = nTyVarList ⇔ F) ∧ (nPas = nTyVarList ⇔ F) ∧ (nPapp = nTyVarList ⇔ F) ∧
  (nPType = nTyVarList ⇔ F) ∧ (nPTbase = nTyVarList ⇔ F) ∧ (nPEsfx = nTyVarList ⇔ F) ∧ (nPEs = nTyVarList ⇔ F) ∧
  (nPE = nTyVarList ⇔ F) ∧ (nPConApp = nTyVarList ⇔ F) ∧ (nOptionalSignatureAscription = nTyVarList ⇔ F) ∧
  (nOptTypEqn = nTyVarList ⇔ F) ∧ (nOpID = nTyVarList ⇔ F) ∧ (nNonETopLevelDecs = nTyVarList ⇔ F) ∧
  (nMultOps = nTyVarList ⇔ F) ∧ (nModPath = nTyVarList ⇔ F) ∧ (nListOps = nTyVarList ⇔ F) ∧
  (nLetDecs = nTyVarList ⇔ F) ∧ (nLetDec = nTyVarList ⇔ F) ∧ (nFQV = nTyVarList ⇔ F) ∧ (nFDecl = nTyVarList ⇔ F) ∧
  (nEtyped = nTyVarList ⇔ F) ∧ (nEtuple = nTyVarList ⇔ F) ∧ (nEseq = nTyVarList ⇔ F) ∧ (nErel = nTyVarList ⇔ F) ∧
  (nEmult = nTyVarList ⇔ F) ∧ (nElogicOR = nTyVarList ⇔ F) ∧ (nElogicAND = nTyVarList ⇔ F) ∧
  (nEliteral = nTyVarList ⇔ F) ∧ (nElistop = nTyVarList ⇔ F) ∧ (nElist2 = nTyVarList ⇔ F) ∧ (nElist1 = nTyVarList ⇔ F) ∧
  (nEhandle = nTyVarList ⇔ F) ∧ (nEcomp = nTyVarList ⇔ F) ∧ (nEbefore = nTyVarList ⇔ F) ∧ (nEbase = nTyVarList ⇔ F) ∧
  (nEapp = nTyVarList ⇔ F) ∧ (nEadd = nTyVarList ⇔ F) ∧ (nE = nTyVarList ⇔ F) ∧ (nDtypeDecls = nTyVarList ⇔ F) ∧
  (nDtypeDecl = nTyVarList ⇔ F) ∧ (nDtypeCons = nTyVarList ⇔ F) ∧ (nDecls = nTyVarList ⇔ F) ∧ (nDecl = nTyVarList ⇔ F) ∧
  (nDconstructor = nTyVarList ⇔ F) ∧ (nDType = nTyVarList ⇔ F) ∧ (nConstructorName = nTyVarList ⇔ F) ∧
  (nCompOps = nTyVarList ⇔ F) ∧ (nAndFDecls = nTyVarList ⇔ F) ∧ (nAddOps = nTyVarList ⇔ F) ∧
  (nTyOp = nTopLevelDecs ⇔ F) ∧ (nTyOp = nTbaseList ⇔ F) ∧ (nTyOp = nTbase ⇔ F) ∧ (nTyOp = nStructure ⇔ F) ∧
  (nTyOp = nStructName ⇔ F) ∧ (nTyOp = nSpecLineList ⇔ F) ∧ (nTyOp = nSpecLine ⇔ F) ∧ (nTyOp = nSignatureValue ⇔ F) ∧
  (nTyOp = nRelOps ⇔ F) ∧ (nTyOp = nPtuple ⇔ F) ∧ (nTyOp = nPcons ⇔ F) ∧ (nTyOp = nPbaseList1 ⇔ F) ∧
  (nTyOp = nPbase ⇔ F) ∧ (nTyOp = nPatternList ⇔ F) ∧ (nTyOp = nPattern ⇔ F) ∧ (nTyOp = nPas ⇔ F) ∧
  (nTyOp = nPapp ⇔ F) ∧ (nTyOp = nPType ⇔ F) ∧ (nTyOp = nPTbase ⇔ F) ∧ (nTyOp = nPEsfx ⇔ F) ∧ (nTyOp = nPEs ⇔ F) ∧
  (nTyOp = nPE ⇔ F) ∧ (nTyOp = nPConApp ⇔ F) ∧ (nTyOp = nOptionalSignatureAscription ⇔ F) ∧ (nTyOp = nOptTypEqn ⇔ F) ∧
  (nTyOp = nOpID ⇔ F) ∧ (nTyOp = nNonETopLevelDecs ⇔ F) ∧ (nTyOp = nMultOps ⇔ F) ∧ (nTyOp = nModPath ⇔ F) ∧
  (nTyOp = nListOps ⇔ F) ∧ (nTyOp = nLetDecs ⇔ F) ∧ (nTyOp = nLetDec ⇔ F) ∧ (nTyOp = nFQV ⇔ F) ∧ (nTyOp = nFDecl ⇔ F) ∧
  (nTyOp = nEtyped ⇔ F) ∧ (nTyOp = nEtuple ⇔ F) ∧ (nTyOp = nEseq ⇔ F) ∧ (nTyOp = nErel ⇔ F) ∧ (nTyOp = nEmult ⇔ F) ∧
  (nTyOp = nElogicOR ⇔ F) ∧ (nTyOp = nElogicAND ⇔ F) ∧ (nTyOp = nEliteral ⇔ F) ∧ (nTyOp = nElistop ⇔ F) ∧
  (nTyOp = nElist2 ⇔ F) ∧ (nTyOp = nElist1 ⇔ F) ∧ (nTyOp = nEhandle ⇔ F) ∧ (nTyOp = nEcomp ⇔ F) ∧
  (nTyOp = nEbefore ⇔ F) ∧ (nTyOp = nEbase ⇔ F) ∧ (nTyOp = nEapp ⇔ F) ∧ (nTyOp = nEadd ⇔ F) ∧ (nTyOp = nE ⇔ F) ∧
  (nTyOp = nDtypeDecls ⇔ F) ∧ (nTyOp = nDtypeDecl ⇔ F) ∧ (nTyOp = nDtypeCons ⇔ F) ∧ (nTyOp = nDecls ⇔ F) ∧
  (nTyOp = nDecl ⇔ F) ∧ (nTyOp = nDconstructor ⇔ F) ∧ (nTyOp = nDType ⇔ F) ∧ (nTyOp = nConstructorName ⇔ F) ∧
  (nTyOp = nCompOps ⇔ F) ∧ (nTyOp = nAndFDecls ⇔ F) ∧ (nTyOp = nAddOps ⇔ F) ∧ (nTopLevelDecs = nTyOp ⇔ F) ∧
  (nTbaseList = nTyOp ⇔ F) ∧ (nTbase = nTyOp ⇔ F) ∧ (nStructure = nTyOp ⇔ F) ∧ (nStructName = nTyOp ⇔ F) ∧
  (nSpecLineList = nTyOp ⇔ F) ∧ (nSpecLine = nTyOp ⇔ F) ∧ (nSignatureValue = nTyOp ⇔ F) ∧ (nRelOps = nTyOp ⇔ F) ∧
  (nPtuple = nTyOp ⇔ F) ∧ (nPcons = nTyOp ⇔ F) ∧ (nPbaseList1 = nTyOp ⇔ F) ∧ (nPbase = nTyOp ⇔ F) ∧
  (nPatternList = nTyOp ⇔ F) ∧ (nPattern = nTyOp ⇔ F) ∧ (nPas = nTyOp ⇔ F) ∧ (nPapp = nTyOp ⇔ F) ∧
  (nPType = nTyOp ⇔ F) ∧ (nPTbase = nTyOp ⇔ F) ∧ (nPEsfx = nTyOp ⇔ F) ∧ (nPEs = nTyOp ⇔ F) ∧ (nPE = nTyOp ⇔ F) ∧
  (nPConApp = nTyOp ⇔ F) ∧ (nOptionalSignatureAscription = nTyOp ⇔ F) ∧ (nOptTypEqn = nTyOp ⇔ F) ∧ (nOpID = nTyOp ⇔ F) ∧
  (nNonETopLevelDecs = nTyOp ⇔ F) ∧ (nMultOps = nTyOp ⇔ F) ∧ (nModPath = nTyOp ⇔ F) ∧ (nListOps = nTyOp ⇔ F) ∧
  (nLetDecs = nTyOp ⇔ F) ∧ (nLetDec = nTyOp ⇔ F) ∧ (nFQV = nTyOp ⇔ F) ∧ (nFDecl = nTyOp ⇔ F) ∧ (nEtyped = nTyOp ⇔ F) ∧
  (nEtuple = nTyOp ⇔ F) ∧ (nEseq = nTyOp ⇔ F) ∧ (nErel = nTyOp ⇔ F) ∧ (nEmult = nTyOp ⇔ F) ∧ (nElogicOR = nTyOp ⇔ F) ∧
  (nElogicAND = nTyOp ⇔ F) ∧ (nEliteral = nTyOp ⇔ F) ∧ (nElistop = nTyOp ⇔ F) ∧ (nElist2 = nTyOp ⇔ F) ∧
  (nElist1 = nTyOp ⇔ F) ∧ (nEhandle = nTyOp ⇔ F) ∧ (nEcomp = nTyOp ⇔ F) ∧ (nEbefore = nTyOp ⇔ F) ∧
  (nEbase = nTyOp ⇔ F) ∧ (nEapp = nTyOp ⇔ F) ∧ (nEadd = nTyOp ⇔ F) ∧ (nE = nTyOp ⇔ F) ∧ (nDtypeDecls = nTyOp ⇔ F) ∧
  (nDtypeDecl = nTyOp ⇔ F) ∧ (nDtypeCons = nTyOp ⇔ F) ∧ (nDecls = nTyOp ⇔ F) ∧ (nDecl = nTyOp ⇔ F) ∧
  (nDconstructor = nTyOp ⇔ F) ∧ (nDType = nTyOp ⇔ F) ∧ (nConstructorName = nTyOp ⇔ F) ∧ (nCompOps = nTyOp ⇔ F) ∧
  (nAndFDecls = nTyOp ⇔ F) ∧ (nAddOps = nTyOp ⇔ F) ∧ (nTopLevelDecs = nTbaseList ⇔ F) ∧ (nTopLevelDecs = nTbase ⇔ F) ∧
  (nTopLevelDecs = nStructure ⇔ F) ∧ (nTopLevelDecs = nStructName ⇔ F) ∧ (nTopLevelDecs = nSpecLineList ⇔ F) ∧
  (nTopLevelDecs = nSpecLine ⇔ F) ∧ (nTopLevelDecs = nSignatureValue ⇔ F) ∧ (nTopLevelDecs = nRelOps ⇔ F) ∧
  (nTopLevelDecs = nPtuple ⇔ F) ∧ (nTopLevelDecs = nPcons ⇔ F) ∧ (nTopLevelDecs = nPbaseList1 ⇔ F) ∧
  (nTopLevelDecs = nPbase ⇔ F) ∧ (nTopLevelDecs = nPatternList ⇔ F) ∧ (nTopLevelDecs = nPattern ⇔ F) ∧
  (nTopLevelDecs = nPas ⇔ F) ∧ (nTopLevelDecs = nPapp ⇔ F) ∧ (nTopLevelDecs = nPType ⇔ F) ∧
  (nTopLevelDecs = nPTbase ⇔ F) ∧ (nTopLevelDecs = nPEsfx ⇔ F) ∧ (nTopLevelDecs = nPEs ⇔ F) ∧
  (nTopLevelDecs = nPE ⇔ F) ∧ (nTopLevelDecs = nPConApp ⇔ F) ∧ (nTopLevelDecs = nOptionalSignatureAscription ⇔ F) ∧
  (nTopLevelDecs = nOptTypEqn ⇔ F) ∧ (nTopLevelDecs = nOpID ⇔ F) ∧ (nTopLevelDecs = nNonETopLevelDecs ⇔ F) ∧
  (nTopLevelDecs = nMultOps ⇔ F) ∧ (nTopLevelDecs = nModPath ⇔ F) ∧ (nTopLevelDecs = nListOps ⇔ F) ∧
  (nTopLevelDecs = nLetDecs ⇔ F) ∧ (nTopLevelDecs = nLetDec ⇔ F) ∧ (nTopLevelDecs = nFQV ⇔ F) ∧
  (nTopLevelDecs = nFDecl ⇔ F) ∧ (nTopLevelDecs = nEtyped ⇔ F) ∧ (nTopLevelDecs = nEtuple ⇔ F) ∧
  (nTopLevelDecs = nEseq ⇔ F) ∧ (nTopLevelDecs = nErel ⇔ F) ∧ (nTopLevelDecs = nEmult ⇔ F) ∧
  (nTopLevelDecs = nElogicOR ⇔ F) ∧ (nTopLevelDecs = nElogicAND ⇔ F) ∧ (nTopLevelDecs = nEliteral ⇔ F) ∧
  (nTopLevelDecs = nElistop ⇔ F) ∧ (nTopLevelDecs = nElist2 ⇔ F) ∧ (nTopLevelDecs = nElist1 ⇔ F) ∧
  (nTopLevelDecs = nEhandle ⇔ F) ∧ (nTopLevelDecs = nEcomp ⇔ F) ∧ (nTopLevelDecs = nEbefore ⇔ F) ∧
  (nTopLevelDecs = nEbase ⇔ F) ∧ (nTopLevelDecs = nEapp ⇔ F) ∧ (nTopLevelDecs = nEadd ⇔ F) ∧ (nTopLevelDecs = nE ⇔ F) ∧
  (nTopLevelDecs = nDtypeDecls ⇔ F) ∧ (nTopLevelDecs = nDtypeDecl ⇔ F) ∧ (nTopLevelDecs = nDtypeCons ⇔ F) ∧
  (nTopLevelDecs = nDecls ⇔ F) ∧ (nTopLevelDecs = nDecl ⇔ F) ∧ (nTopLevelDecs = nDconstructor ⇔ F) ∧
  (nTopLevelDecs = nDType ⇔ F) ∧ (nTopLevelDecs = nConstructorName ⇔ F) ∧ (nTopLevelDecs = nCompOps ⇔ F) ∧
  (nTopLevelDecs = nAndFDecls ⇔ F) ∧ (nTopLevelDecs = nAddOps ⇔ F) ∧ (nTbaseList = nTopLevelDecs ⇔ F) ∧
  (nTbase = nTopLevelDecs ⇔ F) ∧ (nStructure = nTopLevelDecs ⇔ F) ∧ (nStructName = nTopLevelDecs ⇔ F) ∧
  (nSpecLineList = nTopLevelDecs ⇔ F) ∧ (nSpecLine = nTopLevelDecs ⇔ F) ∧ (nSignatureValue = nTopLevelDecs ⇔ F) ∧
  (nRelOps = nTopLevelDecs ⇔ F) ∧ (nPtuple = nTopLevelDecs ⇔ F) ∧ (nPcons = nTopLevelDecs ⇔ F) ∧
  (nPbaseList1 = nTopLevelDecs ⇔ F) ∧ (nPbase = nTopLevelDecs ⇔ F) ∧ (nPatternList = nTopLevelDecs ⇔ F) ∧
  (nPattern = nTopLevelDecs ⇔ F) ∧ (nPas = nTopLevelDecs ⇔ F) ∧ (nPapp = nTopLevelDecs ⇔ F) ∧
  (nPType = nTopLevelDecs ⇔ F) ∧ (nPTbase = nTopLevelDecs ⇔ F) ∧ (nPEsfx = nTopLevelDecs ⇔ F) ∧
  (nPEs = nTopLevelDecs ⇔ F) ∧ (nPE = nTopLevelDecs ⇔ F) ∧ (nPConApp = nTopLevelDecs ⇔ F) ∧
  (nOptionalSignatureAscription = nTopLevelDecs ⇔ F) ∧ (nOptTypEqn = nTopLevelDecs ⇔ F) ∧ (nOpID = nTopLevelDecs ⇔ F) ∧
  (nNonETopLevelDecs = nTopLevelDecs ⇔ F) ∧ (nMultOps = nTopLevelDecs ⇔ F) ∧ (nModPath = nTopLevelDecs ⇔ F) ∧
  (nListOps = nTopLevelDecs ⇔ F) ∧ (nLetDecs = nTopLevelDecs ⇔ F) ∧ (nLetDec = nTopLevelDecs ⇔ F) ∧
  (nFQV = nTopLevelDecs ⇔ F) ∧ (nFDecl = nTopLevelDecs ⇔ F) ∧ (nEtyped = nTopLevelDecs ⇔ F) ∧
  (nEtuple = nTopLevelDecs ⇔ F) ∧ (nEseq = nTopLevelDecs ⇔ F) ∧ (nErel = nTopLevelDecs ⇔ F) ∧
  (nEmult = nTopLevelDecs ⇔ F) ∧ (nElogicOR = nTopLevelDecs ⇔ F) ∧ (nElogicAND = nTopLevelDecs ⇔ F) ∧
  (nEliteral = nTopLevelDecs ⇔ F) ∧ (nElistop = nTopLevelDecs ⇔ F) ∧ (nElist2 = nTopLevelDecs ⇔ F) ∧
  (nElist1 = nTopLevelDecs ⇔ F) ∧ (nEhandle = nTopLevelDecs ⇔ F) ∧ (nEcomp = nTopLevelDecs ⇔ F) ∧
  (nEbefore = nTopLevelDecs ⇔ F) ∧ (nEbase = nTopLevelDecs ⇔ F) ∧ (nEapp = nTopLevelDecs ⇔ F) ∧
  (nEadd = nTopLevelDecs ⇔ F) ∧ (nE = nTopLevelDecs ⇔ F) ∧ (nDtypeDecls = nTopLevelDecs ⇔ F) ∧
  (nDtypeDecl = nTopLevelDecs ⇔ F) ∧ (nDtypeCons = nTopLevelDecs ⇔ F) ∧ (nDecls = nTopLevelDecs ⇔ F) ∧
  (nDecl = nTopLevelDecs ⇔ F) ∧ (nDconstructor = nTopLevelDecs ⇔ F) ∧ (nDType = nTopLevelDecs ⇔ F) ∧
  (nConstructorName = nTopLevelDecs ⇔ F) ∧ (nCompOps = nTopLevelDecs ⇔ F) ∧ (nAndFDecls = nTopLevelDecs ⇔ F) ∧
  (nAddOps = nTopLevelDecs ⇔ F) ∧ (nTbaseList = nTbase ⇔ F) ∧ (nTbaseList = nStructure ⇔ F) ∧
  (nTbaseList = nStructName ⇔ F) ∧ (nTbaseList = nSpecLineList ⇔ F) ∧ (nTbaseList = nSpecLine ⇔ F) ∧
  (nTbaseList = nSignatureValue ⇔ F) ∧ (nTbaseList = nRelOps ⇔ F) ∧ (nTbaseList = nPtuple ⇔ F) ∧
  (nTbaseList = nPcons ⇔ F) ∧ (nTbaseList = nPbaseList1 ⇔ F) ∧ (nTbaseList = nPbase ⇔ F) ∧
  (nTbaseList = nPatternList ⇔ F) ∧ (nTbaseList = nPattern ⇔ F) ∧ (nTbaseList = nPas ⇔ F) ∧ (nTbaseList = nPapp ⇔ F) ∧
  (nTbaseList = nPType ⇔ F) ∧ (nTbaseList = nPTbase ⇔ F) ∧ (nTbaseList = nPEsfx ⇔ F) ∧ (nTbaseList = nPEs ⇔ F) ∧
  (nTbaseList = nPE ⇔ F) ∧ (nTbaseList = nPConApp ⇔ F) ∧ (nTbaseList = nOptionalSignatureAscription ⇔ F) ∧
  (nTbaseList = nOptTypEqn ⇔ F) ∧ (nTbaseList = nOpID ⇔ F) ∧ (nTbaseList = nNonETopLevelDecs ⇔ F) ∧
  (nTbaseList = nMultOps ⇔ F) ∧ (nTbaseList = nModPath ⇔ F) ∧ (nTbaseList = nListOps ⇔ F) ∧
  (nTbaseList = nLetDecs ⇔ F) ∧ (nTbaseList = nLetDec ⇔ F) ∧ (nTbaseList = nFQV ⇔ F) ∧ (nTbaseList = nFDecl ⇔ F) ∧
  (nTbaseList = nEtyped ⇔ F) ∧ (nTbaseList = nEtuple ⇔ F) ∧ (nTbaseList = nEseq ⇔ F) ∧ (nTbaseList = nErel ⇔ F) ∧
  (nTbaseList = nEmult ⇔ F) ∧ (nTbaseList = nElogicOR ⇔ F) ∧ (nTbaseList = nElogicAND ⇔ F) ∧
  (nTbaseList = nEliteral ⇔ F) ∧ (nTbaseList = nElistop ⇔ F) ∧ (nTbaseList = nElist2 ⇔ F) ∧ (nTbaseList = nElist1 ⇔ F) ∧
  (nTbaseList = nEhandle ⇔ F) ∧ (nTbaseList = nEcomp ⇔ F) ∧ (nTbaseList = nEbefore ⇔ F) ∧ (nTbaseList = nEbase ⇔ F) ∧
  (nTbaseList = nEapp ⇔ F) ∧ (nTbaseList = nEadd ⇔ F) ∧ (nTbaseList = nE ⇔ F) ∧ (nTbaseList = nDtypeDecls ⇔ F) ∧
  (nTbaseList = nDtypeDecl ⇔ F) ∧ (nTbaseList = nDtypeCons ⇔ F) ∧ (nTbaseList = nDecls ⇔ F) ∧ (nTbaseList = nDecl ⇔ F) ∧
  (nTbaseList = nDconstructor ⇔ F) ∧ (nTbaseList = nDType ⇔ F) ∧ (nTbaseList = nConstructorName ⇔ F) ∧
  (nTbaseList = nCompOps ⇔ F) ∧ (nTbaseList = nAndFDecls ⇔ F) ∧ (nTbaseList = nAddOps ⇔ F) ∧ (nTbase = nTbaseList ⇔ F) ∧
  (nStructure = nTbaseList ⇔ F) ∧ (nStructName = nTbaseList ⇔ F) ∧ (nSpecLineList = nTbaseList ⇔ F) ∧
  (nSpecLine = nTbaseList ⇔ F) ∧ (nSignatureValue = nTbaseList ⇔ F) ∧ (nRelOps = nTbaseList ⇔ F) ∧
  (nPtuple = nTbaseList ⇔ F) ∧ (nPcons = nTbaseList ⇔ F) ∧ (nPbaseList1 = nTbaseList ⇔ F) ∧ (nPbase = nTbaseList ⇔ F) ∧
  (nPatternList = nTbaseList ⇔ F) ∧ (nPattern = nTbaseList ⇔ F) ∧ (nPas = nTbaseList ⇔ F) ∧ (nPapp = nTbaseList ⇔ F) ∧
  (nPType = nTbaseList ⇔ F) ∧ (nPTbase = nTbaseList ⇔ F) ∧ (nPEsfx = nTbaseList ⇔ F) ∧ (nPEs = nTbaseList ⇔ F) ∧
  (nPE = nTbaseList ⇔ F) ∧ (nPConApp = nTbaseList ⇔ F) ∧ (nOptionalSignatureAscription = nTbaseList ⇔ F) ∧
  (nOptTypEqn = nTbaseList ⇔ F) ∧ (nOpID = nTbaseList ⇔ F) ∧ (nNonETopLevelDecs = nTbaseList ⇔ F) ∧
  (nMultOps = nTbaseList ⇔ F) ∧ (nModPath = nTbaseList ⇔ F) ∧ (nListOps = nTbaseList ⇔ F) ∧
  (nLetDecs = nTbaseList ⇔ F) ∧ (nLetDec = nTbaseList ⇔ F) ∧ (nFQV = nTbaseList ⇔ F) ∧ (nFDecl = nTbaseList ⇔ F) ∧
  (nEtyped = nTbaseList ⇔ F) ∧ (nEtuple = nTbaseList ⇔ F) ∧ (nEseq = nTbaseList ⇔ F) ∧ (nErel = nTbaseList ⇔ F) ∧
  (nEmult = nTbaseList ⇔ F) ∧ (nElogicOR = nTbaseList ⇔ F) ∧ (nElogicAND = nTbaseList ⇔ F) ∧
  (nEliteral = nTbaseList ⇔ F) ∧ (nElistop = nTbaseList ⇔ F) ∧ (nElist2 = nTbaseList ⇔ F) ∧ (nElist1 = nTbaseList ⇔ F) ∧
  (nEhandle = nTbaseList ⇔ F) ∧ (nEcomp = nTbaseList ⇔ F) ∧ (nEbefore = nTbaseList ⇔ F) ∧ (nEbase = nTbaseList ⇔ F) ∧
  (nEapp = nTbaseList ⇔ F) ∧ (nEadd = nTbaseList ⇔ F) ∧ (nE = nTbaseList ⇔ F) ∧ (nDtypeDecls = nTbaseList ⇔ F) ∧
  (nDtypeDecl = nTbaseList ⇔ F) ∧ (nDtypeCons = nTbaseList ⇔ F) ∧ (nDecls = nTbaseList ⇔ F) ∧ (nDecl = nTbaseList ⇔ F) ∧
  (nDconstructor = nTbaseList ⇔ F) ∧ (nDType = nTbaseList ⇔ F) ∧ (nConstructorName = nTbaseList ⇔ F) ∧
  (nCompOps = nTbaseList ⇔ F) ∧ (nAndFDecls = nTbaseList ⇔ F) ∧ (nAddOps = nTbaseList ⇔ F) ∧ (nTbase = nStructure ⇔ F) ∧
  (nTbase = nStructName ⇔ F) ∧ (nTbase = nSpecLineList ⇔ F) ∧ (nTbase = nSpecLine ⇔ F) ∧
  (nTbase = nSignatureValue ⇔ F) ∧ (nTbase = nRelOps ⇔ F) ∧ (nTbase = nPtuple ⇔ F) ∧ (nTbase = nPcons ⇔ F) ∧
  (nTbase = nPbaseList1 ⇔ F) ∧ (nTbase = nPbase ⇔ F) ∧ (nTbase = nPatternList ⇔ F) ∧ (nTbase = nPattern ⇔ F) ∧
  (nTbase = nPas ⇔ F) ∧ (nTbase = nPapp ⇔ F) ∧ (nTbase = nPType ⇔ F) ∧ (nTbase = nPTbase ⇔ F) ∧ (nTbase = nPEsfx ⇔ F) ∧
  (nTbase = nPEs ⇔ F) ∧ (nTbase = nPE ⇔ F) ∧ (nTbase = nPConApp ⇔ F) ∧ (nTbase = nOptionalSignatureAscription ⇔ F) ∧
  (nTbase = nOptTypEqn ⇔ F) ∧ (nTbase = nOpID ⇔ F) ∧ (nTbase = nNonETopLevelDecs ⇔ F) ∧ (nTbase = nMultOps ⇔ F) ∧
  (nTbase = nModPath ⇔ F) ∧ (nTbase = nListOps ⇔ F) ∧ (nTbase = nLetDecs ⇔ F) ∧ (nTbase = nLetDec ⇔ F) ∧
  (nTbase = nFQV ⇔ F) ∧ (nTbase = nFDecl ⇔ F) ∧ (nTbase = nEtyped ⇔ F) ∧ (nTbase = nEtuple ⇔ F) ∧ (nTbase = nEseq ⇔ F) ∧
  (nTbase = nErel ⇔ F) ∧ (nTbase = nEmult ⇔ F) ∧ (nTbase = nElogicOR ⇔ F) ∧ (nTbase = nElogicAND ⇔ F) ∧
  (nTbase = nEliteral ⇔ F) ∧ (nTbase = nElistop ⇔ F) ∧ (nTbase = nElist2 ⇔ F) ∧ (nTbase = nElist1 ⇔ F) ∧
  (nTbase = nEhandle ⇔ F) ∧ (nTbase = nEcomp ⇔ F) ∧ (nTbase = nEbefore ⇔ F) ∧ (nTbase = nEbase ⇔ F) ∧
  (nTbase = nEapp ⇔ F) ∧ (nTbase = nEadd ⇔ F) ∧ (nTbase = nE ⇔ F) ∧ (nTbase = nDtypeDecls ⇔ F) ∧
  (nTbase = nDtypeDecl ⇔ F) ∧ (nTbase = nDtypeCons ⇔ F) ∧ (nTbase = nDecls ⇔ F) ∧ (nTbase = nDecl ⇔ F) ∧
  (nTbase = nDconstructor ⇔ F) ∧ (nTbase = nDType ⇔ F) ∧ (nTbase = nConstructorName ⇔ F) ∧ (nTbase = nCompOps ⇔ F) ∧
  (nTbase = nAndFDecls ⇔ F) ∧ (nTbase = nAddOps ⇔ F) ∧ (nStructure = nTbase ⇔ F) ∧ (nStructName = nTbase ⇔ F) ∧
  (nSpecLineList = nTbase ⇔ F) ∧ (nSpecLine = nTbase ⇔ F) ∧ (nSignatureValue = nTbase ⇔ F) ∧ (nRelOps = nTbase ⇔ F) ∧
  (nPtuple = nTbase ⇔ F) ∧ (nPcons = nTbase ⇔ F) ∧ (nPbaseList1 = nTbase ⇔ F) ∧ (nPbase = nTbase ⇔ F) ∧
  (nPatternList = nTbase ⇔ F) ∧ (nPattern = nTbase ⇔ F) ∧ (nPas = nTbase ⇔ F) ∧ (nPapp = nTbase ⇔ F) ∧
  (nPType = nTbase ⇔ F) ∧ (nPTbase = nTbase ⇔ F) ∧ (nPEsfx = nTbase ⇔ F) ∧ (nPEs = nTbase ⇔ F) ∧ (nPE = nTbase ⇔ F) ∧
  (nPConApp = nTbase ⇔ F) ∧ (nOptionalSignatureAscription = nTbase ⇔ F) ∧ (nOptTypEqn = nTbase ⇔ F) ∧
  (nOpID = nTbase ⇔ F) ∧ (nNonETopLevelDecs = nTbase ⇔ F) ∧ (nMultOps = nTbase ⇔ F) ∧ (nModPath = nTbase ⇔ F) ∧
  (nListOps = nTbase ⇔ F) ∧ (nLetDecs = nTbase ⇔ F) ∧ (nLetDec = nTbase ⇔ F) ∧ (nFQV = nTbase ⇔ F) ∧
  (nFDecl = nTbase ⇔ F) ∧ (nEtyped = nTbase ⇔ F) ∧ (nEtuple = nTbase ⇔ F) ∧ (nEseq = nTbase ⇔ F) ∧
  (nErel = nTbase ⇔ F) ∧ (nEmult = nTbase ⇔ F) ∧ (nElogicOR = nTbase ⇔ F) ∧ (nElogicAND = nTbase ⇔ F) ∧
  (nEliteral = nTbase ⇔ F) ∧ (nElistop = nTbase ⇔ F) ∧ (nElist2 = nTbase ⇔ F) ∧ (nElist1 = nTbase ⇔ F) ∧
  (nEhandle = nTbase ⇔ F) ∧ (nEcomp = nTbase ⇔ F) ∧ (nEbefore = nTbase ⇔ F) ∧ (nEbase = nTbase ⇔ F) ∧
  (nEapp = nTbase ⇔ F) ∧ (nEadd = nTbase ⇔ F) ∧ (nE = nTbase ⇔ F) ∧ (nDtypeDecls = nTbase ⇔ F) ∧
  (nDtypeDecl = nTbase ⇔ F) ∧ (nDtypeCons = nTbase ⇔ F) ∧ (nDecls = nTbase ⇔ F) ∧ (nDecl = nTbase ⇔ F) ∧
  (nDconstructor = nTbase ⇔ F) ∧ (nDType = nTbase ⇔ F) ∧ (nConstructorName = nTbase ⇔ F) ∧ (nCompOps = nTbase ⇔ F) ∧
  (nAndFDecls = nTbase ⇔ F) ∧ (nAddOps = nTbase ⇔ F) ∧ (nStructure = nStructName ⇔ F) ∧
  (nStructure = nSpecLineList ⇔ F) ∧ (nStructure = nSpecLine ⇔ F) ∧ (nStructure = nSignatureValue ⇔ F) ∧
  (nStructure = nRelOps ⇔ F) ∧ (nStructure = nPtuple ⇔ F) ∧ (nStructure = nPcons ⇔ F) ∧ (nStructure = nPbaseList1 ⇔ F) ∧
  (nStructure = nPbase ⇔ F) ∧ (nStructure = nPatternList ⇔ F) ∧ (nStructure = nPattern ⇔ F) ∧ (nStructure = nPas ⇔ F) ∧
  (nStructure = nPapp ⇔ F) ∧ (nStructure = nPType ⇔ F) ∧ (nStructure = nPTbase ⇔ F) ∧ (nStructure = nPEsfx ⇔ F) ∧
  (nStructure = nPEs ⇔ F) ∧ (nStructure = nPE ⇔ F) ∧ (nStructure = nPConApp ⇔ F) ∧
  (nStructure = nOptionalSignatureAscription ⇔ F) ∧ (nStructure = nOptTypEqn ⇔ F) ∧ (nStructure = nOpID ⇔ F) ∧
  (nStructure = nNonETopLevelDecs ⇔ F) ∧ (nStructure = nMultOps ⇔ F) ∧ (nStructure = nModPath ⇔ F) ∧
  (nStructure = nListOps ⇔ F) ∧ (nStructure = nLetDecs ⇔ F) ∧ (nStructure = nLetDec ⇔ F) ∧ (nStructure = nFQV ⇔ F) ∧
  (nStructure = nFDecl ⇔ F) ∧ (nStructure = nEtyped ⇔ F) ∧ (nStructure = nEtuple ⇔ F) ∧ (nStructure = nEseq ⇔ F) ∧
  (nStructure = nErel ⇔ F) ∧ (nStructure = nEmult ⇔ F) ∧ (nStructure = nElogicOR ⇔ F) ∧ (nStructure = nElogicAND ⇔ F) ∧
  (nStructure = nEliteral ⇔ F) ∧ (nStructure = nElistop ⇔ F) ∧ (nStructure = nElist2 ⇔ F) ∧ (nStructure = nElist1 ⇔ F) ∧
  (nStructure = nEhandle ⇔ F) ∧ (nStructure = nEcomp ⇔ F) ∧ (nStructure = nEbefore ⇔ F) ∧ (nStructure = nEbase ⇔ F) ∧
  (nStructure = nEapp ⇔ F) ∧ (nStructure = nEadd ⇔ F) ∧ (nStructure = nE ⇔ F) ∧ (nStructure = nDtypeDecls ⇔ F) ∧
  (nStructure = nDtypeDecl ⇔ F) ∧ (nStructure = nDtypeCons ⇔ F) ∧ (nStructure = nDecls ⇔ F) ∧ (nStructure = nDecl ⇔ F) ∧
  (nStructure = nDconstructor ⇔ F) ∧ (nStructure = nDType ⇔ F) ∧ (nStructure = nConstructorName ⇔ F) ∧
  (nStructure = nCompOps ⇔ F) ∧ (nStructure = nAndFDecls ⇔ F) ∧ (nStructure = nAddOps ⇔ F) ∧
  (nStructName = nStructure ⇔ F) ∧ (nSpecLineList = nStructure ⇔ F) ∧ (nSpecLine = nStructure ⇔ F) ∧
  (nSignatureValue = nStructure ⇔ F) ∧ (nRelOps = nStructure ⇔ F) ∧ (nPtuple = nStructure ⇔ F) ∧
  (nPcons = nStructure ⇔ F) ∧ (nPbaseList1 = nStructure ⇔ F) ∧ (nPbase = nStructure ⇔ F) ∧
  (nPatternList = nStructure ⇔ F) ∧ (nPattern = nStructure ⇔ F) ∧ (nPas = nStructure ⇔ F) ∧ (nPapp = nStructure ⇔ F) ∧
  (nPType = nStructure ⇔ F) ∧ (nPTbase = nStructure ⇔ F) ∧ (nPEsfx = nStructure ⇔ F) ∧ (nPEs = nStructure ⇔ F) ∧
  (nPE = nStructure ⇔ F) ∧ (nPConApp = nStructure ⇔ F) ∧ (nOptionalSignatureAscription = nStructure ⇔ F) ∧
  (nOptTypEqn = nStructure ⇔ F) ∧ (nOpID = nStructure ⇔ F) ∧ (nNonETopLevelDecs = nStructure ⇔ F) ∧
  (nMultOps = nStructure ⇔ F) ∧ (nModPath = nStructure ⇔ F) ∧ (nListOps = nStructure ⇔ F) ∧
  (nLetDecs = nStructure ⇔ F) ∧ (nLetDec = nStructure ⇔ F) ∧ (nFQV = nStructure ⇔ F) ∧ (nFDecl = nStructure ⇔ F) ∧
  (nEtyped = nStructure ⇔ F) ∧ (nEtuple = nStructure ⇔ F) ∧ (nEseq = nStructure ⇔ F) ∧ (nErel = nStructure ⇔ F) ∧
  (nEmult = nStructure ⇔ F) ∧ (nElogicOR = nStructure ⇔ F) ∧ (nElogicAND = nStructure ⇔ F) ∧
  (nEliteral = nStructure ⇔ F) ∧ (nElistop = nStructure ⇔ F) ∧ (nElist2 = nStructure ⇔ F) ∧ (nElist1 = nStructure ⇔ F) ∧
  (nEhandle = nStructure ⇔ F) ∧ (nEcomp = nStructure ⇔ F) ∧ (nEbefore = nStructure ⇔ F) ∧ (nEbase = nStructure ⇔ F) ∧
  (nEapp = nStructure ⇔ F) ∧ (nEadd = nStructure ⇔ F) ∧ (nE = nStructure ⇔ F) ∧ (nDtypeDecls = nStructure ⇔ F) ∧
  (nDtypeDecl = nStructure ⇔ F) ∧ (nDtypeCons = nStructure ⇔ F) ∧ (nDecls = nStructure ⇔ F) ∧ (nDecl = nStructure ⇔ F) ∧
  (nDconstructor = nStructure ⇔ F) ∧ (nDType = nStructure ⇔ F) ∧ (nConstructorName = nStructure ⇔ F) ∧
  (nCompOps = nStructure ⇔ F) ∧ (nAndFDecls = nStructure ⇔ F) ∧ (nAddOps = nStructure ⇔ F) ∧
  (nStructName = nSpecLineList ⇔ F) ∧ (nStructName = nSpecLine ⇔ F) ∧ (nStructName = nSignatureValue ⇔ F) ∧
  (nStructName = nRelOps ⇔ F) ∧ (nStructName = nPtuple ⇔ F) ∧ (nStructName = nPcons ⇔ F) ∧
  (nStructName = nPbaseList1 ⇔ F) ∧ (nStructName = nPbase ⇔ F) ∧ (nStructName = nPatternList ⇔ F) ∧
  (nStructName = nPattern ⇔ F) ∧ (nStructName = nPas ⇔ F) ∧ (nStructName = nPapp ⇔ F) ∧ (nStructName = nPType ⇔ F) ∧
  (nStructName = nPTbase ⇔ F) ∧ (nStructName = nPEsfx ⇔ F) ∧ (nStructName = nPEs ⇔ F) ∧ (nStructName = nPE ⇔ F) ∧
  (nStructName = nPConApp ⇔ F) ∧ (nStructName = nOptionalSignatureAscription ⇔ F) ∧ (nStructName = nOptTypEqn ⇔ F) ∧
  (nStructName = nOpID ⇔ F) ∧ (nStructName = nNonETopLevelDecs ⇔ F) ∧ (nStructName = nMultOps ⇔ F) ∧
  (nStructName = nModPath ⇔ F) ∧ (nStructName = nListOps ⇔ F) ∧ (nStructName = nLetDecs ⇔ F) ∧
  (nStructName = nLetDec ⇔ F) ∧ (nStructName = nFQV ⇔ F) ∧ (nStructName = nFDecl ⇔ F) ∧ (nStructName = nEtyped ⇔ F) ∧
  (nStructName = nEtuple ⇔ F) ∧ (nStructName = nEseq ⇔ F) ∧ (nStructName = nErel ⇔ F) ∧ (nStructName = nEmult ⇔ F) ∧
  (nStructName = nElogicOR ⇔ F) ∧ (nStructName = nElogicAND ⇔ F) ∧ (nStructName = nEliteral ⇔ F) ∧
  (nStructName = nElistop ⇔ F) ∧ (nStructName = nElist2 ⇔ F) ∧ (nStructName = nElist1 ⇔ F) ∧
  (nStructName = nEhandle ⇔ F) ∧ (nStructName = nEcomp ⇔ F) ∧ (nStructName = nEbefore ⇔ F) ∧
  (nStructName = nEbase ⇔ F) ∧ (nStructName = nEapp ⇔ F) ∧ (nStructName = nEadd ⇔ F) ∧ (nStructName = nE ⇔ F) ∧
  (nStructName = nDtypeDecls ⇔ F) ∧ (nStructName = nDtypeDecl ⇔ F) ∧ (nStructName = nDtypeCons ⇔ F) ∧
  (nStructName = nDecls ⇔ F) ∧ (nStructName = nDecl ⇔ F) ∧ (nStructName = nDconstructor ⇔ F) ∧
  (nStructName = nDType ⇔ F) ∧ (nStructName = nConstructorName ⇔ F) ∧ (nStructName = nCompOps ⇔ F) ∧
  (nStructName = nAndFDecls ⇔ F) ∧ (nStructName = nAddOps ⇔ F) ∧ (nSpecLineList = nStructName ⇔ F) ∧
  (nSpecLine = nStructName ⇔ F) ∧ (nSignatureValue = nStructName ⇔ F) ∧ (nRelOps = nStructName ⇔ F) ∧
  (nPtuple = nStructName ⇔ F) ∧ (nPcons = nStructName ⇔ F) ∧ (nPbaseList1 = nStructName ⇔ F) ∧
  (nPbase = nStructName ⇔ F) ∧ (nPatternList = nStructName ⇔ F) ∧ (nPattern = nStructName ⇔ F) ∧
  (nPas = nStructName ⇔ F) ∧ (nPapp = nStructName ⇔ F) ∧ (nPType = nStructName ⇔ F) ∧ (nPTbase = nStructName ⇔ F) ∧
  (nPEsfx = nStructName ⇔ F) ∧ (nPEs = nStructName ⇔ F) ∧ (nPE = nStructName ⇔ F) ∧ (nPConApp = nStructName ⇔ F) ∧
  (nOptionalSignatureAscription = nStructName ⇔ F) ∧ (nOptTypEqn = nStructName ⇔ F) ∧ (nOpID = nStructName ⇔ F) ∧
  (nNonETopLevelDecs = nStructName ⇔ F) ∧ (nMultOps = nStructName ⇔ F) ∧ (nModPath = nStructName ⇔ F) ∧
  (nListOps = nStructName ⇔ F) ∧ (nLetDecs = nStructName ⇔ F) ∧ (nLetDec = nStructName ⇔ F) ∧ (nFQV = nStructName ⇔ F) ∧
  (nFDecl = nStructName ⇔ F) ∧ (nEtyped = nStructName ⇔ F) ∧ (nEtuple = nStructName ⇔ F) ∧ (nEseq = nStructName ⇔ F) ∧
  (nErel = nStructName ⇔ F) ∧ (nEmult = nStructName ⇔ F) ∧ (nElogicOR = nStructName ⇔ F) ∧
  (nElogicAND = nStructName ⇔ F) ∧ (nEliteral = nStructName ⇔ F) ∧ (nElistop = nStructName ⇔ F) ∧
  (nElist2 = nStructName ⇔ F) ∧ (nElist1 = nStructName ⇔ F) ∧ (nEhandle = nStructName ⇔ F) ∧
  (nEcomp = nStructName ⇔ F) ∧ (nEbefore = nStructName ⇔ F) ∧ (nEbase = nStructName ⇔ F) ∧ (nEapp = nStructName ⇔ F) ∧
  (nEadd = nStructName ⇔ F) ∧ (nE = nStructName ⇔ F) ∧ (nDtypeDecls = nStructName ⇔ F) ∧
  (nDtypeDecl = nStructName ⇔ F) ∧ (nDtypeCons = nStructName ⇔ F) ∧ (nDecls = nStructName ⇔ F) ∧
  (nDecl = nStructName ⇔ F) ∧ (nDconstructor = nStructName ⇔ F) ∧ (nDType = nStructName ⇔ F) ∧
  (nConstructorName = nStructName ⇔ F) ∧ (nCompOps = nStructName ⇔ F) ∧ (nAndFDecls = nStructName ⇔ F) ∧
  (nAddOps = nStructName ⇔ F) ∧ (nSpecLineList = nSpecLine ⇔ F) ∧ (nSpecLineList = nSignatureValue ⇔ F) ∧
  (nSpecLineList = nRelOps ⇔ F) ∧ (nSpecLineList = nPtuple ⇔ F) ∧ (nSpecLineList = nPcons ⇔ F) ∧
  (nSpecLineList = nPbaseList1 ⇔ F) ∧ (nSpecLineList = nPbase ⇔ F) ∧ (nSpecLineList = nPatternList ⇔ F) ∧
  (nSpecLineList = nPattern ⇔ F) ∧ (nSpecLineList = nPas ⇔ F) ∧ (nSpecLineList = nPapp ⇔ F) ∧
  (nSpecLineList = nPType ⇔ F) ∧ (nSpecLineList = nPTbase ⇔ F) ∧ (nSpecLineList = nPEsfx ⇔ F) ∧
  (nSpecLineList = nPEs ⇔ F) ∧ (nSpecLineList = nPE ⇔ F) ∧ (nSpecLineList = nPConApp ⇔ F) ∧
  (nSpecLineList = nOptionalSignatureAscription ⇔ F) ∧ (nSpecLineList = nOptTypEqn ⇔ F) ∧ (nSpecLineList = nOpID ⇔ F) ∧
  (nSpecLineList = nNonETopLevelDecs ⇔ F) ∧ (nSpecLineList = nMultOps ⇔ F) ∧ (nSpecLineList = nModPath ⇔ F) ∧
  (nSpecLineList = nListOps ⇔ F) ∧ (nSpecLineList = nLetDecs ⇔ F) ∧ (nSpecLineList = nLetDec ⇔ F) ∧
  (nSpecLineList = nFQV ⇔ F) ∧ (nSpecLineList = nFDecl ⇔ F) ∧ (nSpecLineList = nEtyped ⇔ F) ∧
  (nSpecLineList = nEtuple ⇔ F) ∧ (nSpecLineList = nEseq ⇔ F) ∧ (nSpecLineList = nErel ⇔ F) ∧
  (nSpecLineList = nEmult ⇔ F) ∧ (nSpecLineList = nElogicOR ⇔ F) ∧ (nSpecLineList = nElogicAND ⇔ F) ∧
  (nSpecLineList = nEliteral ⇔ F) ∧ (nSpecLineList = nElistop ⇔ F) ∧ (nSpecLineList = nElist2 ⇔ F) ∧
  (nSpecLineList = nElist1 ⇔ F) ∧ (nSpecLineList = nEhandle ⇔ F) ∧ (nSpecLineList = nEcomp ⇔ F) ∧
  (nSpecLineList = nEbefore ⇔ F) ∧ (nSpecLineList = nEbase ⇔ F) ∧ (nSpecLineList = nEapp ⇔ F) ∧
  (nSpecLineList = nEadd ⇔ F) ∧ (nSpecLineList = nE ⇔ F) ∧ (nSpecLineList = nDtypeDecls ⇔ F) ∧
  (nSpecLineList = nDtypeDecl ⇔ F) ∧ (nSpecLineList = nDtypeCons ⇔ F) ∧ (nSpecLineList = nDecls ⇔ F) ∧
  (nSpecLineList = nDecl ⇔ F) ∧ (nSpecLineList = nDconstructor ⇔ F) ∧ (nSpecLineList = nDType ⇔ F) ∧
  (nSpecLineList = nConstructorName ⇔ F) ∧ (nSpecLineList = nCompOps ⇔ F) ∧ (nSpecLineList = nAndFDecls ⇔ F) ∧
  (nSpecLineList = nAddOps ⇔ F) ∧ (nSpecLine = nSpecLineList ⇔ F) ∧ (nSignatureValue = nSpecLineList ⇔ F) ∧
  (nRelOps = nSpecLineList ⇔ F) ∧ (nPtuple = nSpecLineList ⇔ F) ∧ (nPcons = nSpecLineList ⇔ F) ∧
  (nPbaseList1 = nSpecLineList ⇔ F) ∧ (nPbase = nSpecLineList ⇔ F) ∧ (nPatternList = nSpecLineList ⇔ F) ∧
  (nPattern = nSpecLineList ⇔ F) ∧ (nPas = nSpecLineList ⇔ F) ∧ (nPapp = nSpecLineList ⇔ F) ∧
  (nPType = nSpecLineList ⇔ F) ∧ (nPTbase = nSpecLineList ⇔ F) ∧ (nPEsfx = nSpecLineList ⇔ F) ∧
  (nPEs = nSpecLineList ⇔ F) ∧ (nPE = nSpecLineList ⇔ F) ∧ (nPConApp = nSpecLineList ⇔ F) ∧
  (nOptionalSignatureAscription = nSpecLineList ⇔ F) ∧ (nOptTypEqn = nSpecLineList ⇔ F) ∧ (nOpID = nSpecLineList ⇔ F) ∧
  (nNonETopLevelDecs = nSpecLineList ⇔ F) ∧ (nMultOps = nSpecLineList ⇔ F) ∧ (nModPath = nSpecLineList ⇔ F) ∧
  (nListOps = nSpecLineList ⇔ F) ∧ (nLetDecs = nSpecLineList ⇔ F) ∧ (nLetDec = nSpecLineList ⇔ F) ∧
  (nFQV = nSpecLineList ⇔ F) ∧ (nFDecl = nSpecLineList ⇔ F) ∧ (nEtyped = nSpecLineList ⇔ F) ∧
  (nEtuple = nSpecLineList ⇔ F) ∧ (nEseq = nSpecLineList ⇔ F) ∧ (nErel = nSpecLineList ⇔ F) ∧
  (nEmult = nSpecLineList ⇔ F) ∧ (nElogicOR = nSpecLineList ⇔ F) ∧ (nElogicAND = nSpecLineList ⇔ F) ∧
  (nEliteral = nSpecLineList ⇔ F) ∧ (nElistop = nSpecLineList ⇔ F) ∧ (nElist2 = nSpecLineList ⇔ F) ∧
  (nElist1 = nSpecLineList ⇔ F) ∧ (nEhandle = nSpecLineList ⇔ F) ∧ (nEcomp = nSpecLineList ⇔ F) ∧
  (nEbefore = nSpecLineList ⇔ F) ∧ (nEbase = nSpecLineList ⇔ F) ∧ (nEapp = nSpecLineList ⇔ F) ∧
  (nEadd = nSpecLineList ⇔ F) ∧ (nE = nSpecLineList ⇔ F) ∧ (nDtypeDecls = nSpecLineList ⇔ F) ∧
  (nDtypeDecl = nSpecLineList ⇔ F) ∧ (nDtypeCons = nSpecLineList ⇔ F) ∧ (nDecls = nSpecLineList ⇔ F) ∧
  (nDecl = nSpecLineList ⇔ F) ∧ (nDconstructor = nSpecLineList ⇔ F) ∧ (nDType = nSpecLineList ⇔ F) ∧
  (nConstructorName = nSpecLineList ⇔ F) ∧ (nCompOps = nSpecLineList ⇔ F) ∧ (nAndFDecls = nSpecLineList ⇔ F) ∧
  (nAddOps = nSpecLineList ⇔ F) ∧ (nSpecLine = nSignatureValue ⇔ F) ∧ (nSpecLine = nRelOps ⇔ F) ∧
  (nSpecLine = nPtuple ⇔ F) ∧ (nSpecLine = nPcons ⇔ F) ∧ (nSpecLine = nPbaseList1 ⇔ F) ∧ (nSpecLine = nPbase ⇔ F) ∧
  (nSpecLine = nPatternList ⇔ F) ∧ (nSpecLine = nPattern ⇔ F) ∧ (nSpecLine = nPas ⇔ F) ∧ (nSpecLine = nPapp ⇔ F) ∧
  (nSpecLine = nPType ⇔ F) ∧ (nSpecLine = nPTbase ⇔ F) ∧ (nSpecLine = nPEsfx ⇔ F) ∧ (nSpecLine = nPEs ⇔ F) ∧
  (nSpecLine = nPE ⇔ F) ∧ (nSpecLine = nPConApp ⇔ F) ∧ (nSpecLine = nOptionalSignatureAscription ⇔ F) ∧
  (nSpecLine = nOptTypEqn ⇔ F) ∧ (nSpecLine = nOpID ⇔ F) ∧ (nSpecLine = nNonETopLevelDecs ⇔ F) ∧
  (nSpecLine = nMultOps ⇔ F) ∧ (nSpecLine = nModPath ⇔ F) ∧ (nSpecLine = nListOps ⇔ F) ∧ (nSpecLine = nLetDecs ⇔ F) ∧
  (nSpecLine = nLetDec ⇔ F) ∧ (nSpecLine = nFQV ⇔ F) ∧ (nSpecLine = nFDecl ⇔ F) ∧ (nSpecLine = nEtyped ⇔ F) ∧
  (nSpecLine = nEtuple ⇔ F) ∧ (nSpecLine = nEseq ⇔ F) ∧ (nSpecLine = nErel ⇔ F) ∧ (nSpecLine = nEmult ⇔ F) ∧
  (nSpecLine = nElogicOR ⇔ F) ∧ (nSpecLine = nElogicAND ⇔ F) ∧ (nSpecLine = nEliteral ⇔ F) ∧
  (nSpecLine = nElistop ⇔ F) ∧ (nSpecLine = nElist2 ⇔ F) ∧ (nSpecLine = nElist1 ⇔ F) ∧ (nSpecLine = nEhandle ⇔ F) ∧
  (nSpecLine = nEcomp ⇔ F) ∧ (nSpecLine = nEbefore ⇔ F) ∧ (nSpecLine = nEbase ⇔ F) ∧ (nSpecLine = nEapp ⇔ F) ∧
  (nSpecLine = nEadd ⇔ F) ∧ (nSpecLine = nE ⇔ F) ∧ (nSpecLine = nDtypeDecls ⇔ F) ∧ (nSpecLine = nDtypeDecl ⇔ F) ∧
  (nSpecLine = nDtypeCons ⇔ F) ∧ (nSpecLine = nDecls ⇔ F) ∧ (nSpecLine = nDecl ⇔ F) ∧ (nSpecLine = nDconstructor ⇔ F) ∧
  (nSpecLine = nDType ⇔ F) ∧ (nSpecLine = nConstructorName ⇔ F) ∧ (nSpecLine = nCompOps ⇔ F) ∧
  (nSpecLine = nAndFDecls ⇔ F) ∧ (nSpecLine = nAddOps ⇔ F) ∧ (nSignatureValue = nSpecLine ⇔ F) ∧
  (nRelOps = nSpecLine ⇔ F) ∧ (nPtuple = nSpecLine ⇔ F) ∧ (nPcons = nSpecLine ⇔ F) ∧ (nPbaseList1 = nSpecLine ⇔ F) ∧
  (nPbase = nSpecLine ⇔ F) ∧ (nPatternList = nSpecLine ⇔ F) ∧ (nPattern = nSpecLine ⇔ F) ∧ (nPas = nSpecLine ⇔ F) ∧
  (nPapp = nSpecLine ⇔ F) ∧ (nPType = nSpecLine ⇔ F) ∧ (nPTbase = nSpecLine ⇔ F) ∧ (nPEsfx = nSpecLine ⇔ F) ∧
  (nPEs = nSpecLine ⇔ F) ∧ (nPE = nSpecLine ⇔ F) ∧ (nPConApp = nSpecLine ⇔ F) ∧
  (nOptionalSignatureAscription = nSpecLine ⇔ F) ∧ (nOptTypEqn = nSpecLine ⇔ F) ∧ (nOpID = nSpecLine ⇔ F) ∧
  (nNonETopLevelDecs = nSpecLine ⇔ F) ∧ (nMultOps = nSpecLine ⇔ F) ∧ (nModPath = nSpecLine ⇔ F) ∧
  (nListOps = nSpecLine ⇔ F) ∧ (nLetDecs = nSpecLine ⇔ F) ∧ (nLetDec = nSpecLine ⇔ F) ∧ (nFQV = nSpecLine ⇔ F) ∧
  (nFDecl = nSpecLine ⇔ F) ∧ (nEtyped = nSpecLine ⇔ F) ∧ (nEtuple = nSpecLine ⇔ F) ∧ (nEseq = nSpecLine ⇔ F) ∧
  (nErel = nSpecLine ⇔ F) ∧ (nEmult = nSpecLine ⇔ F) ∧ (nElogicOR = nSpecLine ⇔ F) ∧ (nElogicAND = nSpecLine ⇔ F) ∧
  (nEliteral = nSpecLine ⇔ F) ∧ (nElistop = nSpecLine ⇔ F) ∧ (nElist2 = nSpecLine ⇔ F) ∧ (nElist1 = nSpecLine ⇔ F) ∧
  (nEhandle = nSpecLine ⇔ F) ∧ (nEcomp = nSpecLine ⇔ F) ∧ (nEbefore = nSpecLine ⇔ F) ∧ (nEbase = nSpecLine ⇔ F) ∧
  (nEapp = nSpecLine ⇔ F) ∧ (nEadd = nSpecLine ⇔ F) ∧ (nE = nSpecLine ⇔ F) ∧ (nDtypeDecls = nSpecLine ⇔ F) ∧
  (nDtypeDecl = nSpecLine ⇔ F) ∧ (nDtypeCons = nSpecLine ⇔ F) ∧ (nDecls = nSpecLine ⇔ F) ∧ (nDecl = nSpecLine ⇔ F) ∧
  (nDconstructor = nSpecLine ⇔ F) ∧ (nDType = nSpecLine ⇔ F) ∧ (nConstructorName = nSpecLine ⇔ F) ∧
  (nCompOps = nSpecLine ⇔ F) ∧ (nAndFDecls = nSpecLine ⇔ F) ∧ (nAddOps = nSpecLine ⇔ F) ∧
  (nSignatureValue = nRelOps ⇔ F) ∧ (nSignatureValue = nPtuple ⇔ F) ∧ (nSignatureValue = nPcons ⇔ F) ∧
  (nSignatureValue = nPbaseList1 ⇔ F) ∧ (nSignatureValue = nPbase ⇔ F) ∧ (nSignatureValue = nPatternList ⇔ F) ∧
  (nSignatureValue = nPattern ⇔ F) ∧ (nSignatureValue = nPas ⇔ F) ∧ (nSignatureValue = nPapp ⇔ F) ∧
  (nSignatureValue = nPType ⇔ F) ∧ (nSignatureValue = nPTbase ⇔ F) ∧ (nSignatureValue = nPEsfx ⇔ F) ∧
  (nSignatureValue = nPEs ⇔ F) ∧ (nSignatureValue = nPE ⇔ F) ∧ (nSignatureValue = nPConApp ⇔ F) ∧
  (nSignatureValue = nOptionalSignatureAscription ⇔ F) ∧ (nSignatureValue = nOptTypEqn ⇔ F) ∧
  (nSignatureValue = nOpID ⇔ F) ∧ (nSignatureValue = nNonETopLevelDecs ⇔ F) ∧ (nSignatureValue = nMultOps ⇔ F) ∧
  (nSignatureValue = nModPath ⇔ F) ∧ (nSignatureValue = nListOps ⇔ F) ∧ (nSignatureValue = nLetDecs ⇔ F) ∧
  (nSignatureValue = nLetDec ⇔ F) ∧ (nSignatureValue = nFQV ⇔ F) ∧ (nSignatureValue = nFDecl ⇔ F) ∧
  (nSignatureValue = nEtyped ⇔ F) ∧ (nSignatureValue = nEtuple ⇔ F) ∧ (nSignatureValue = nEseq ⇔ F) ∧
  (nSignatureValue = nErel ⇔ F) ∧ (nSignatureValue = nEmult ⇔ F) ∧ (nSignatureValue = nElogicOR ⇔ F) ∧
  (nSignatureValue = nElogicAND ⇔ F) ∧ (nSignatureValue = nEliteral ⇔ F) ∧ (nSignatureValue = nElistop ⇔ F) ∧
  (nSignatureValue = nElist2 ⇔ F) ∧ (nSignatureValue = nElist1 ⇔ F) ∧ (nSignatureValue = nEhandle ⇔ F) ∧
  (nSignatureValue = nEcomp ⇔ F) ∧ (nSignatureValue = nEbefore ⇔ F) ∧ (nSignatureValue = nEbase ⇔ F) ∧
  (nSignatureValue = nEapp ⇔ F) ∧ (nSignatureValue = nEadd ⇔ F) ∧ (nSignatureValue = nE ⇔ F) ∧
  (nSignatureValue = nDtypeDecls ⇔ F) ∧ (nSignatureValue = nDtypeDecl ⇔ F) ∧ (nSignatureValue = nDtypeCons ⇔ F) ∧
  (nSignatureValue = nDecls ⇔ F) ∧ (nSignatureValue = nDecl ⇔ F) ∧ (nSignatureValue = nDconstructor ⇔ F) ∧
  (nSignatureValue = nDType ⇔ F) ∧ (nSignatureValue = nConstructorName ⇔ F) ∧ (nSignatureValue = nCompOps ⇔ F) ∧
  (nSignatureValue = nAndFDecls ⇔ F) ∧ (nSignatureValue = nAddOps ⇔ F) ∧ (nRelOps = nSignatureValue ⇔ F) ∧
  (nPtuple = nSignatureValue ⇔ F) ∧ (nPcons = nSignatureValue ⇔ F) ∧ (nPbaseList1 = nSignatureValue ⇔ F) ∧
  (nPbase = nSignatureValue ⇔ F) ∧ (nPatternList = nSignatureValue ⇔ F) ∧ (nPattern = nSignatureValue ⇔ F) ∧
  (nPas = nSignatureValue ⇔ F) ∧ (nPapp = nSignatureValue ⇔ F) ∧ (nPType = nSignatureValue ⇔ F) ∧
  (nPTbase = nSignatureValue ⇔ F) ∧ (nPEsfx = nSignatureValue ⇔ F) ∧ (nPEs = nSignatureValue ⇔ F) ∧
  (nPE = nSignatureValue ⇔ F) ∧ (nPConApp = nSignatureValue ⇔ F) ∧
  (nOptionalSignatureAscription = nSignatureValue ⇔ F) ∧ (nOptTypEqn = nSignatureValue ⇔ F) ∧
  (nOpID = nSignatureValue ⇔ F) ∧ (nNonETopLevelDecs = nSignatureValue ⇔ F) ∧ (nMultOps = nSignatureValue ⇔ F) ∧
  (nModPath = nSignatureValue ⇔ F) ∧ (nListOps = nSignatureValue ⇔ F) ∧ (nLetDecs = nSignatureValue ⇔ F) ∧
  (nLetDec = nSignatureValue ⇔ F) ∧ (nFQV = nSignatureValue ⇔ F) ∧ (nFDecl = nSignatureValue ⇔ F) ∧
  (nEtyped = nSignatureValue ⇔ F) ∧ (nEtuple = nSignatureValue ⇔ F) ∧ (nEseq = nSignatureValue ⇔ F) ∧
  (nErel = nSignatureValue ⇔ F) ∧ (nEmult = nSignatureValue ⇔ F) ∧ (nElogicOR = nSignatureValue ⇔ F) ∧
  (nElogicAND = nSignatureValue ⇔ F) ∧ (nEliteral = nSignatureValue ⇔ F) ∧ (nElistop = nSignatureValue ⇔ F) ∧
  (nElist2 = nSignatureValue ⇔ F) ∧ (nElist1 = nSignatureValue ⇔ F) ∧ (nEhandle = nSignatureValue ⇔ F) ∧
  (nEcomp = nSignatureValue ⇔ F) ∧ (nEbefore = nSignatureValue ⇔ F) ∧ (nEbase = nSignatureValue ⇔ F) ∧
  (nEapp = nSignatureValue ⇔ F) ∧ (nEadd = nSignatureValue ⇔ F) ∧ (nE = nSignatureValue ⇔ F) ∧
  (nDtypeDecls = nSignatureValue ⇔ F) ∧ (nDtypeDecl = nSignatureValue ⇔ F) ∧ (nDtypeCons = nSignatureValue ⇔ F) ∧
  (nDecls = nSignatureValue ⇔ F) ∧ (nDecl = nSignatureValue ⇔ F) ∧ (nDconstructor = nSignatureValue ⇔ F) ∧
  (nDType = nSignatureValue ⇔ F) ∧ (nConstructorName = nSignatureValue ⇔ F) ∧ (nCompOps = nSignatureValue ⇔ F) ∧
  (nAndFDecls = nSignatureValue ⇔ F) ∧ (nAddOps = nSignatureValue ⇔ F) ∧ (nRelOps = nPtuple ⇔ F) ∧
  (nRelOps = nPcons ⇔ F) ∧ (nRelOps = nPbaseList1 ⇔ F) ∧ (nRelOps = nPbase ⇔ F) ∧ (nRelOps = nPatternList ⇔ F) ∧
  (nRelOps = nPattern ⇔ F) ∧ (nRelOps = nPas ⇔ F) ∧ (nRelOps = nPapp ⇔ F) ∧ (nRelOps = nPType ⇔ F) ∧
  (nRelOps = nPTbase ⇔ F) ∧ (nRelOps = nPEsfx ⇔ F) ∧ (nRelOps = nPEs ⇔ F) ∧ (nRelOps = nPE ⇔ F) ∧
  (nRelOps = nPConApp ⇔ F) ∧ (nRelOps = nOptionalSignatureAscription ⇔ F) ∧ (nRelOps = nOptTypEqn ⇔ F) ∧
  (nRelOps = nOpID ⇔ F) ∧ (nRelOps = nNonETopLevelDecs ⇔ F) ∧ (nRelOps = nMultOps ⇔ F) ∧ (nRelOps = nModPath ⇔ F) ∧
  (nRelOps = nListOps ⇔ F) ∧ (nRelOps = nLetDecs ⇔ F) ∧ (nRelOps = nLetDec ⇔ F) ∧ (nRelOps = nFQV ⇔ F) ∧
  (nRelOps = nFDecl ⇔ F) ∧ (nRelOps = nEtyped ⇔ F) ∧ (nRelOps = nEtuple ⇔ F) ∧ (nRelOps = nEseq ⇔ F) ∧
  (nRelOps = nErel ⇔ F) ∧ (nRelOps = nEmult ⇔ F) ∧ (nRelOps = nElogicOR ⇔ F) ∧ (nRelOps = nElogicAND ⇔ F) ∧
  (nRelOps = nEliteral ⇔ F) ∧ (nRelOps = nElistop ⇔ F) ∧ (nRelOps = nElist2 ⇔ F) ∧ (nRelOps = nElist1 ⇔ F) ∧
  (nRelOps = nEhandle ⇔ F) ∧ (nRelOps = nEcomp ⇔ F) ∧ (nRelOps = nEbefore ⇔ F) ∧ (nRelOps = nEbase ⇔ F) ∧
  (nRelOps = nEapp ⇔ F) ∧ (nRelOps = nEadd ⇔ F) ∧ (nRelOps = nE ⇔ F) ∧ (nRelOps = nDtypeDecls ⇔ F) ∧
  (nRelOps = nDtypeDecl ⇔ F) ∧ (nRelOps = nDtypeCons ⇔ F) ∧ (nRelOps = nDecls ⇔ F) ∧ (nRelOps = nDecl ⇔ F) ∧
  (nRelOps = nDconstructor ⇔ F) ∧ (nRelOps = nDType ⇔ F) ∧ (nRelOps = nConstructorName ⇔ F) ∧ (nRelOps = nCompOps ⇔ F) ∧
  (nRelOps = nAndFDecls ⇔ F) ∧ (nRelOps = nAddOps ⇔ F) ∧ (nPtuple = nRelOps ⇔ F) ∧ (nPcons = nRelOps ⇔ F) ∧
  (nPbaseList1 = nRelOps ⇔ F) ∧ (nPbase = nRelOps ⇔ F) ∧ (nPatternList = nRelOps ⇔ F) ∧ (nPattern = nRelOps ⇔ F) ∧
  (nPas = nRelOps ⇔ F) ∧ (nPapp = nRelOps ⇔ F) ∧ (nPType = nRelOps ⇔ F) ∧ (nPTbase = nRelOps ⇔ F) ∧
  (nPEsfx = nRelOps ⇔ F) ∧ (nPEs = nRelOps ⇔ F) ∧ (nPE = nRelOps ⇔ F) ∧ (nPConApp = nRelOps ⇔ F) ∧
  (nOptionalSignatureAscription = nRelOps ⇔ F) ∧ (nOptTypEqn = nRelOps ⇔ F) ∧ (nOpID = nRelOps ⇔ F) ∧
  (nNonETopLevelDecs = nRelOps ⇔ F) ∧ (nMultOps = nRelOps ⇔ F) ∧ (nModPath = nRelOps ⇔ F) ∧ (nListOps = nRelOps ⇔ F) ∧
  (nLetDecs = nRelOps ⇔ F) ∧ (nLetDec = nRelOps ⇔ F) ∧ (nFQV = nRelOps ⇔ F) ∧ (nFDecl = nRelOps ⇔ F) ∧
  (nEtyped = nRelOps ⇔ F) ∧ (nEtuple = nRelOps ⇔ F) ∧ (nEseq = nRelOps ⇔ F) ∧ (nErel = nRelOps ⇔ F) ∧
  (nEmult = nRelOps ⇔ F) ∧ (nElogicOR = nRelOps ⇔ F) ∧ (nElogicAND = nRelOps ⇔ F) ∧ (nEliteral = nRelOps ⇔ F) ∧
  (nElistop = nRelOps ⇔ F) ∧ (nElist2 = nRelOps ⇔ F) ∧ (nElist1 = nRelOps ⇔ F) ∧ (nEhandle = nRelOps ⇔ F) ∧
  (nEcomp = nRelOps ⇔ F) ∧ (nEbefore = nRelOps ⇔ F) ∧ (nEbase = nRelOps ⇔ F) ∧ (nEapp = nRelOps ⇔ F) ∧
  (nEadd = nRelOps ⇔ F) ∧ (nE = nRelOps ⇔ F) ∧ (nDtypeDecls = nRelOps ⇔ F) ∧ (nDtypeDecl = nRelOps ⇔ F) ∧
  (nDtypeCons = nRelOps ⇔ F) ∧ (nDecls = nRelOps ⇔ F) ∧ (nDecl = nRelOps ⇔ F) ∧ (nDconstructor = nRelOps ⇔ F) ∧
  (nDType = nRelOps ⇔ F) ∧ (nConstructorName = nRelOps ⇔ F) ∧ (nCompOps = nRelOps ⇔ F) ∧ (nAndFDecls = nRelOps ⇔ F) ∧
  (nAddOps = nRelOps ⇔ F) ∧ (nPtuple = nPcons ⇔ F) ∧ (nPtuple = nPbaseList1 ⇔ F) ∧ (nPtuple = nPbase ⇔ F) ∧
  (nPtuple = nPatternList ⇔ F) ∧ (nPtuple = nPattern ⇔ F) ∧ (nPtuple = nPas ⇔ F) ∧ (nPtuple = nPapp ⇔ F) ∧
  (nPtuple = nPType ⇔ F) ∧ (nPtuple = nPTbase ⇔ F) ∧ (nPtuple = nPEsfx ⇔ F) ∧ (nPtuple = nPEs ⇔ F) ∧
  (nPtuple = nPE ⇔ F) ∧ (nPtuple = nPConApp ⇔ F) ∧ (nPtuple = nOptionalSignatureAscription ⇔ F) ∧
  (nPtuple = nOptTypEqn ⇔ F) ∧ (nPtuple = nOpID ⇔ F) ∧ (nPtuple = nNonETopLevelDecs ⇔ F) ∧ (nPtuple = nMultOps ⇔ F) ∧
  (nPtuple = nModPath ⇔ F) ∧ (nPtuple = nListOps ⇔ F) ∧ (nPtuple = nLetDecs ⇔ F) ∧ (nPtuple = nLetDec ⇔ F) ∧
  (nPtuple = nFQV ⇔ F) ∧ (nPtuple = nFDecl ⇔ F) ∧ (nPtuple = nEtyped ⇔ F) ∧ (nPtuple = nEtuple ⇔ F) ∧
  (nPtuple = nEseq ⇔ F) ∧ (nPtuple = nErel ⇔ F) ∧ (nPtuple = nEmult ⇔ F) ∧ (nPtuple = nElogicOR ⇔ F) ∧
  (nPtuple = nElogicAND ⇔ F) ∧ (nPtuple = nEliteral ⇔ F) ∧ (nPtuple = nElistop ⇔ F) ∧ (nPtuple = nElist2 ⇔ F) ∧
  (nPtuple = nElist1 ⇔ F) ∧ (nPtuple = nEhandle ⇔ F) ∧ (nPtuple = nEcomp ⇔ F) ∧ (nPtuple = nEbefore ⇔ F) ∧
  (nPtuple = nEbase ⇔ F) ∧ (nPtuple = nEapp ⇔ F) ∧ (nPtuple = nEadd ⇔ F) ∧ (nPtuple = nE ⇔ F) ∧
  (nPtuple = nDtypeDecls ⇔ F) ∧ (nPtuple = nDtypeDecl ⇔ F) ∧ (nPtuple = nDtypeCons ⇔ F) ∧ (nPtuple = nDecls ⇔ F) ∧
  (nPtuple = nDecl ⇔ F) ∧ (nPtuple = nDconstructor ⇔ F) ∧ (nPtuple = nDType ⇔ F) ∧ (nPtuple = nConstructorName ⇔ F) ∧
  (nPtuple = nCompOps ⇔ F) ∧ (nPtuple = nAndFDecls ⇔ F) ∧ (nPtuple = nAddOps ⇔ F) ∧ (nPcons = nPtuple ⇔ F) ∧
  (nPbaseList1 = nPtuple ⇔ F) ∧ (nPbase = nPtuple ⇔ F) ∧ (nPatternList = nPtuple ⇔ F) ∧ (nPattern = nPtuple ⇔ F) ∧
  (nPas = nPtuple ⇔ F) ∧ (nPapp = nPtuple ⇔ F) ∧ (nPType = nPtuple ⇔ F) ∧ (nPTbase = nPtuple ⇔ F) ∧
  (nPEsfx = nPtuple ⇔ F) ∧ (nPEs = nPtuple ⇔ F) ∧ (nPE = nPtuple ⇔ F) ∧ (nPConApp = nPtuple ⇔ F) ∧
  (nOptionalSignatureAscription = nPtuple ⇔ F) ∧ (nOptTypEqn = nPtuple ⇔ F) ∧ (nOpID = nPtuple ⇔ F) ∧
  (nNonETopLevelDecs = nPtuple ⇔ F) ∧ (nMultOps = nPtuple ⇔ F) ∧ (nModPath = nPtuple ⇔ F) ∧ (nListOps = nPtuple ⇔ F) ∧
  (nLetDecs = nPtuple ⇔ F) ∧ (nLetDec = nPtuple ⇔ F) ∧ (nFQV = nPtuple ⇔ F) ∧ (nFDecl = nPtuple ⇔ F) ∧
  (nEtyped = nPtuple ⇔ F) ∧ (nEtuple = nPtuple ⇔ F) ∧ (nEseq = nPtuple ⇔ F) ∧ (nErel = nPtuple ⇔ F) ∧
  (nEmult = nPtuple ⇔ F) ∧ (nElogicOR = nPtuple ⇔ F) ∧ (nElogicAND = nPtuple ⇔ F) ∧ (nEliteral = nPtuple ⇔ F) ∧
  (nElistop = nPtuple ⇔ F) ∧ (nElist2 = nPtuple ⇔ F) ∧ (nElist1 = nPtuple ⇔ F) ∧ (nEhandle = nPtuple ⇔ F) ∧
  (nEcomp = nPtuple ⇔ F) ∧ (nEbefore = nPtuple ⇔ F) ∧ (nEbase = nPtuple ⇔ F) ∧ (nEapp = nPtuple ⇔ F) ∧
  (nEadd = nPtuple ⇔ F) ∧ (nE = nPtuple ⇔ F) ∧ (nDtypeDecls = nPtuple ⇔ F) ∧ (nDtypeDecl = nPtuple ⇔ F) ∧
  (nDtypeCons = nPtuple ⇔ F) ∧ (nDecls = nPtuple ⇔ F) ∧ (nDecl = nPtuple ⇔ F) ∧ (nDconstructor = nPtuple ⇔ F) ∧
  (nDType = nPtuple ⇔ F) ∧ (nConstructorName = nPtuple ⇔ F) ∧ (nCompOps = nPtuple ⇔ F) ∧ (nAndFDecls = nPtuple ⇔ F) ∧
  (nAddOps = nPtuple ⇔ F) ∧ (nPcons = nPbaseList1 ⇔ F) ∧ (nPcons = nPbase ⇔ F) ∧ (nPcons = nPatternList ⇔ F) ∧
  (nPcons = nPattern ⇔ F) ∧ (nPcons = nPas ⇔ F) ∧ (nPcons = nPapp ⇔ F) ∧ (nPcons = nPType ⇔ F) ∧
  (nPcons = nPTbase ⇔ F) ∧ (nPcons = nPEsfx ⇔ F) ∧ (nPcons = nPEs ⇔ F) ∧ (nPcons = nPE ⇔ F) ∧ (nPcons = nPConApp ⇔ F) ∧
  (nPcons = nOptionalSignatureAscription ⇔ F) ∧ (nPcons = nOptTypEqn ⇔ F) ∧ (nPcons = nOpID ⇔ F) ∧
  (nPcons = nNonETopLevelDecs ⇔ F) ∧ (nPcons = nMultOps ⇔ F) ∧ (nPcons = nModPath ⇔ F) ∧ (nPcons = nListOps ⇔ F) ∧
  (nPcons = nLetDecs ⇔ F) ∧ (nPcons = nLetDec ⇔ F) ∧ (nPcons = nFQV ⇔ F) ∧ (nPcons = nFDecl ⇔ F) ∧
  (nPcons = nEtyped ⇔ F) ∧ (nPcons = nEtuple ⇔ F) ∧ (nPcons = nEseq ⇔ F) ∧ (nPcons = nErel ⇔ F) ∧
  (nPcons = nEmult ⇔ F) ∧ (nPcons = nElogicOR ⇔ F) ∧ (nPcons = nElogicAND ⇔ F) ∧ (nPcons = nEliteral ⇔ F) ∧
  (nPcons = nElistop ⇔ F) ∧ (nPcons = nElist2 ⇔ F) ∧ (nPcons = nElist1 ⇔ F) ∧ (nPcons = nEhandle ⇔ F) ∧
  (nPcons = nEcomp ⇔ F) ∧ (nPcons = nEbefore ⇔ F) ∧ (nPcons = nEbase ⇔ F) ∧ (nPcons = nEapp ⇔ F) ∧
  (nPcons = nEadd ⇔ F) ∧ (nPcons = nE ⇔ F) ∧ (nPcons = nDtypeDecls ⇔ F) ∧ (nPcons = nDtypeDecl ⇔ F) ∧
  (nPcons = nDtypeCons ⇔ F) ∧ (nPcons = nDecls ⇔ F) ∧ (nPcons = nDecl ⇔ F) ∧ (nPcons = nDconstructor ⇔ F) ∧
  (nPcons = nDType ⇔ F) ∧ (nPcons = nConstructorName ⇔ F) ∧ (nPcons = nCompOps ⇔ F) ∧ (nPcons = nAndFDecls ⇔ F) ∧
  (nPcons = nAddOps ⇔ F) ∧ (nPbaseList1 = nPcons ⇔ F) ∧ (nPbase = nPcons ⇔ F) ∧ (nPatternList = nPcons ⇔ F) ∧
  (nPattern = nPcons ⇔ F) ∧ (nPas = nPcons ⇔ F) ∧ (nPapp = nPcons ⇔ F) ∧ (nPType = nPcons ⇔ F) ∧
  (nPTbase = nPcons ⇔ F) ∧ (nPEsfx = nPcons ⇔ F) ∧ (nPEs = nPcons ⇔ F) ∧ (nPE = nPcons ⇔ F) ∧ (nPConApp = nPcons ⇔ F) ∧
  (nOptionalSignatureAscription = nPcons ⇔ F) ∧ (nOptTypEqn = nPcons ⇔ F) ∧ (nOpID = nPcons ⇔ F) ∧
  (nNonETopLevelDecs = nPcons ⇔ F) ∧ (nMultOps = nPcons ⇔ F) ∧ (nModPath = nPcons ⇔ F) ∧ (nListOps = nPcons ⇔ F) ∧
  (nLetDecs = nPcons ⇔ F) ∧ (nLetDec = nPcons ⇔ F) ∧ (nFQV = nPcons ⇔ F) ∧ (nFDecl = nPcons ⇔ F) ∧
  (nEtyped = nPcons ⇔ F) ∧ (nEtuple = nPcons ⇔ F) ∧ (nEseq = nPcons ⇔ F) ∧ (nErel = nPcons ⇔ F) ∧
  (nEmult = nPcons ⇔ F) ∧ (nElogicOR = nPcons ⇔ F) ∧ (nElogicAND = nPcons ⇔ F) ∧ (nEliteral = nPcons ⇔ F) ∧
  (nElistop = nPcons ⇔ F) ∧ (nElist2 = nPcons ⇔ F) ∧ (nElist1 = nPcons ⇔ F) ∧ (nEhandle = nPcons ⇔ F) ∧
  (nEcomp = nPcons ⇔ F) ∧ (nEbefore = nPcons ⇔ F) ∧ (nEbase = nPcons ⇔ F) ∧ (nEapp = nPcons ⇔ F) ∧
  (nEadd = nPcons ⇔ F) ∧ (nE = nPcons ⇔ F) ∧ (nDtypeDecls = nPcons ⇔ F) ∧ (nDtypeDecl = nPcons ⇔ F) ∧
  (nDtypeCons = nPcons ⇔ F) ∧ (nDecls = nPcons ⇔ F) ∧ (nDecl = nPcons ⇔ F) ∧ (nDconstructor = nPcons ⇔ F) ∧
  (nDType = nPcons ⇔ F) ∧ (nConstructorName = nPcons ⇔ F) ∧ (nCompOps = nPcons ⇔ F) ∧ (nAndFDecls = nPcons ⇔ F) ∧
  (nAddOps = nPcons ⇔ F) ∧ (nPbaseList1 = nPbase ⇔ F) ∧ (nPbaseList1 = nPatternList ⇔ F) ∧
  (nPbaseList1 = nPattern ⇔ F) ∧ (nPbaseList1 = nPas ⇔ F) ∧ (nPbaseList1 = nPapp ⇔ F) ∧ (nPbaseList1 = nPType ⇔ F) ∧
  (nPbaseList1 = nPTbase ⇔ F) ∧ (nPbaseList1 = nPEsfx ⇔ F) ∧ (nPbaseList1 = nPEs ⇔ F) ∧ (nPbaseList1 = nPE ⇔ F) ∧
  (nPbaseList1 = nPConApp ⇔ F) ∧ (nPbaseList1 = nOptionalSignatureAscription ⇔ F) ∧ (nPbaseList1 = nOptTypEqn ⇔ F) ∧
  (nPbaseList1 = nOpID ⇔ F) ∧ (nPbaseList1 = nNonETopLevelDecs ⇔ F) ∧ (nPbaseList1 = nMultOps ⇔ F) ∧
  (nPbaseList1 = nModPath ⇔ F) ∧ (nPbaseList1 = nListOps ⇔ F) ∧ (nPbaseList1 = nLetDecs ⇔ F) ∧
  (nPbaseList1 = nLetDec ⇔ F) ∧ (nPbaseList1 = nFQV ⇔ F) ∧ (nPbaseList1 = nFDecl ⇔ F) ∧ (nPbaseList1 = nEtyped ⇔ F) ∧
  (nPbaseList1 = nEtuple ⇔ F) ∧ (nPbaseList1 = nEseq ⇔ F) ∧ (nPbaseList1 = nErel ⇔ F) ∧ (nPbaseList1 = nEmult ⇔ F) ∧
  (nPbaseList1 = nElogicOR ⇔ F) ∧ (nPbaseList1 = nElogicAND ⇔ F) ∧ (nPbaseList1 = nEliteral ⇔ F) ∧
  (nPbaseList1 = nElistop ⇔ F) ∧ (nPbaseList1 = nElist2 ⇔ F) ∧ (nPbaseList1 = nElist1 ⇔ F) ∧
  (nPbaseList1 = nEhandle ⇔ F) ∧ (nPbaseList1 = nEcomp ⇔ F) ∧ (nPbaseList1 = nEbefore ⇔ F) ∧
  (nPbaseList1 = nEbase ⇔ F) ∧ (nPbaseList1 = nEapp ⇔ F) ∧ (nPbaseList1 = nEadd ⇔ F) ∧ (nPbaseList1 = nE ⇔ F) ∧
  (nPbaseList1 = nDtypeDecls ⇔ F) ∧ (nPbaseList1 = nDtypeDecl ⇔ F) ∧ (nPbaseList1 = nDtypeCons ⇔ F) ∧
  (nPbaseList1 = nDecls ⇔ F) ∧ (nPbaseList1 = nDecl ⇔ F) ∧ (nPbaseList1 = nDconstructor ⇔ F) ∧
  (nPbaseList1 = nDType ⇔ F) ∧ (nPbaseList1 = nConstructorName ⇔ F) ∧ (nPbaseList1 = nCompOps ⇔ F) ∧
  (nPbaseList1 = nAndFDecls ⇔ F) ∧ (nPbaseList1 = nAddOps ⇔ F) ∧ (nPbase = nPbaseList1 ⇔ F) ∧
  (nPatternList = nPbaseList1 ⇔ F) ∧ (nPattern = nPbaseList1 ⇔ F) ∧ (nPas = nPbaseList1 ⇔ F) ∧
  (nPapp = nPbaseList1 ⇔ F) ∧ (nPType = nPbaseList1 ⇔ F) ∧ (nPTbase = nPbaseList1 ⇔ F) ∧ (nPEsfx = nPbaseList1 ⇔ F) ∧
  (nPEs = nPbaseList1 ⇔ F) ∧ (nPE = nPbaseList1 ⇔ F) ∧ (nPConApp = nPbaseList1 ⇔ F) ∧
  (nOptionalSignatureAscription = nPbaseList1 ⇔ F) ∧ (nOptTypEqn = nPbaseList1 ⇔ F) ∧ (nOpID = nPbaseList1 ⇔ F) ∧
  (nNonETopLevelDecs = nPbaseList1 ⇔ F) ∧ (nMultOps = nPbaseList1 ⇔ F) ∧ (nModPath = nPbaseList1 ⇔ F) ∧
  (nListOps = nPbaseList1 ⇔ F) ∧ (nLetDecs = nPbaseList1 ⇔ F) ∧ (nLetDec = nPbaseList1 ⇔ F) ∧ (nFQV = nPbaseList1 ⇔ F) ∧
  (nFDecl = nPbaseList1 ⇔ F) ∧ (nEtyped = nPbaseList1 ⇔ F) ∧ (nEtuple = nPbaseList1 ⇔ F) ∧ (nEseq = nPbaseList1 ⇔ F) ∧
  (nErel = nPbaseList1 ⇔ F) ∧ (nEmult = nPbaseList1 ⇔ F) ∧ (nElogicOR = nPbaseList1 ⇔ F) ∧
  (nElogicAND = nPbaseList1 ⇔ F) ∧ (nEliteral = nPbaseList1 ⇔ F) ∧ (nElistop = nPbaseList1 ⇔ F) ∧
  (nElist2 = nPbaseList1 ⇔ F) ∧ (nElist1 = nPbaseList1 ⇔ F) ∧ (nEhandle = nPbaseList1 ⇔ F) ∧
  (nEcomp = nPbaseList1 ⇔ F) ∧ (nEbefore = nPbaseList1 ⇔ F) ∧ (nEbase = nPbaseList1 ⇔ F) ∧ (nEapp = nPbaseList1 ⇔ F) ∧
  (nEadd = nPbaseList1 ⇔ F) ∧ (nE = nPbaseList1 ⇔ F) ∧ (nDtypeDecls = nPbaseList1 ⇔ F) ∧
  (nDtypeDecl = nPbaseList1 ⇔ F) ∧ (nDtypeCons = nPbaseList1 ⇔ F) ∧ (nDecls = nPbaseList1 ⇔ F) ∧
  (nDecl = nPbaseList1 ⇔ F) ∧ (nDconstructor = nPbaseList1 ⇔ F) ∧ (nDType = nPbaseList1 ⇔ F) ∧
  (nConstructorName = nPbaseList1 ⇔ F) ∧ (nCompOps = nPbaseList1 ⇔ F) ∧ (nAndFDecls = nPbaseList1 ⇔ F) ∧
  (nAddOps = nPbaseList1 ⇔ F) ∧ (nPbase = nPatternList ⇔ F) ∧ (nPbase = nPattern ⇔ F) ∧ (nPbase = nPas ⇔ F) ∧
  (nPbase = nPapp ⇔ F) ∧ (nPbase = nPType ⇔ F) ∧ (nPbase = nPTbase ⇔ F) ∧ (nPbase = nPEsfx ⇔ F) ∧ (nPbase = nPEs ⇔ F) ∧
  (nPbase = nPE ⇔ F) ∧ (nPbase = nPConApp ⇔ F) ∧ (nPbase = nOptionalSignatureAscription ⇔ F) ∧
  (nPbase = nOptTypEqn ⇔ F) ∧ (nPbase = nOpID ⇔ F) ∧ (nPbase = nNonETopLevelDecs ⇔ F) ∧ (nPbase = nMultOps ⇔ F) ∧
  (nPbase = nModPath ⇔ F) ∧ (nPbase = nListOps ⇔ F) ∧ (nPbase = nLetDecs ⇔ F) ∧ (nPbase = nLetDec ⇔ F) ∧
  (nPbase = nFQV ⇔ F) ∧ (nPbase = nFDecl ⇔ F) ∧ (nPbase = nEtyped ⇔ F) ∧ (nPbase = nEtuple ⇔ F) ∧ (nPbase = nEseq ⇔ F) ∧
  (nPbase = nErel ⇔ F) ∧ (nPbase = nEmult ⇔ F) ∧ (nPbase = nElogicOR ⇔ F) ∧ (nPbase = nElogicAND ⇔ F) ∧
  (nPbase = nEliteral ⇔ F) ∧ (nPbase = nElistop ⇔ F) ∧ (nPbase = nElist2 ⇔ F) ∧ (nPbase = nElist1 ⇔ F) ∧
  (nPbase = nEhandle ⇔ F) ∧ (nPbase = nEcomp ⇔ F) ∧ (nPbase = nEbefore ⇔ F) ∧ (nPbase = nEbase ⇔ F) ∧
  (nPbase = nEapp ⇔ F) ∧ (nPbase = nEadd ⇔ F) ∧ (nPbase = nE ⇔ F) ∧ (nPbase = nDtypeDecls ⇔ F) ∧
  (nPbase = nDtypeDecl ⇔ F) ∧ (nPbase = nDtypeCons ⇔ F) ∧ (nPbase = nDecls ⇔ F) ∧ (nPbase = nDecl ⇔ F) ∧
  (nPbase = nDconstructor ⇔ F) ∧ (nPbase = nDType ⇔ F) ∧ (nPbase = nConstructorName ⇔ F) ∧ (nPbase = nCompOps ⇔ F) ∧
  (nPbase = nAndFDecls ⇔ F) ∧ (nPbase = nAddOps ⇔ F) ∧ (nPatternList = nPbase ⇔ F) ∧ (nPattern = nPbase ⇔ F) ∧
  (nPas = nPbase ⇔ F) ∧ (nPapp = nPbase ⇔ F) ∧ (nPType = nPbase ⇔ F) ∧ (nPTbase = nPbase ⇔ F) ∧ (nPEsfx = nPbase ⇔ F) ∧
  (nPEs = nPbase ⇔ F) ∧ (nPE = nPbase ⇔ F) ∧ (nPConApp = nPbase ⇔ F) ∧ (nOptionalSignatureAscription = nPbase ⇔ F) ∧
  (nOptTypEqn = nPbase ⇔ F) ∧ (nOpID = nPbase ⇔ F) ∧ (nNonETopLevelDecs = nPbase ⇔ F) ∧ (nMultOps = nPbase ⇔ F) ∧
  (nModPath = nPbase ⇔ F) ∧ (nListOps = nPbase ⇔ F) ∧ (nLetDecs = nPbase ⇔ F) ∧ (nLetDec = nPbase ⇔ F) ∧
  (nFQV = nPbase ⇔ F) ∧ (nFDecl = nPbase ⇔ F) ∧ (nEtyped = nPbase ⇔ F) ∧ (nEtuple = nPbase ⇔ F) ∧ (nEseq = nPbase ⇔ F) ∧
  (nErel = nPbase ⇔ F) ∧ (nEmult = nPbase ⇔ F) ∧ (nElogicOR = nPbase ⇔ F) ∧ (nElogicAND = nPbase ⇔ F) ∧
  (nEliteral = nPbase ⇔ F) ∧ (nElistop = nPbase ⇔ F) ∧ (nElist2 = nPbase ⇔ F) ∧ (nElist1 = nPbase ⇔ F) ∧
  (nEhandle = nPbase ⇔ F) ∧ (nEcomp = nPbase ⇔ F) ∧ (nEbefore = nPbase ⇔ F) ∧ (nEbase = nPbase ⇔ F) ∧
  (nEapp = nPbase ⇔ F) ∧ (nEadd = nPbase ⇔ F) ∧ (nE = nPbase ⇔ F) ∧ (nDtypeDecls = nPbase ⇔ F) ∧
  (nDtypeDecl = nPbase ⇔ F) ∧ (nDtypeCons = nPbase ⇔ F) ∧ (nDecls = nPbase ⇔ F) ∧ (nDecl = nPbase ⇔ F) ∧
  (nDconstructor = nPbase ⇔ F) ∧ (nDType = nPbase ⇔ F) ∧ (nConstructorName = nPbase ⇔ F) ∧ (nCompOps = nPbase ⇔ F) ∧
  (nAndFDecls = nPbase ⇔ F) ∧ (nAddOps = nPbase ⇔ F) ∧ (nPatternList = nPattern ⇔ F) ∧ (nPatternList = nPas ⇔ F) ∧
  (nPatternList = nPapp ⇔ F) ∧ (nPatternList = nPType ⇔ F) ∧ (nPatternList = nPTbase ⇔ F) ∧
  (nPatternList = nPEsfx ⇔ F) ∧ (nPatternList = nPEs ⇔ F) ∧ (nPatternList = nPE ⇔ F) ∧ (nPatternList = nPConApp ⇔ F) ∧
  (nPatternList = nOptionalSignatureAscription ⇔ F) ∧ (nPatternList = nOptTypEqn ⇔ F) ∧ (nPatternList = nOpID ⇔ F) ∧
  (nPatternList = nNonETopLevelDecs ⇔ F) ∧ (nPatternList = nMultOps ⇔ F) ∧ (nPatternList = nModPath ⇔ F) ∧
  (nPatternList = nListOps ⇔ F) ∧ (nPatternList = nLetDecs ⇔ F) ∧ (nPatternList = nLetDec ⇔ F) ∧
  (nPatternList = nFQV ⇔ F) ∧ (nPatternList = nFDecl ⇔ F) ∧ (nPatternList = nEtyped ⇔ F) ∧
  (nPatternList = nEtuple ⇔ F) ∧ (nPatternList = nEseq ⇔ F) ∧ (nPatternList = nErel ⇔ F) ∧ (nPatternList = nEmult ⇔ F) ∧
  (nPatternList = nElogicOR ⇔ F) ∧ (nPatternList = nElogicAND ⇔ F) ∧ (nPatternList = nEliteral ⇔ F) ∧
  (nPatternList = nElistop ⇔ F) ∧ (nPatternList = nElist2 ⇔ F) ∧ (nPatternList = nElist1 ⇔ F) ∧
  (nPatternList = nEhandle ⇔ F) ∧ (nPatternList = nEcomp ⇔ F) ∧ (nPatternList = nEbefore ⇔ F) ∧
  (nPatternList = nEbase ⇔ F) ∧ (nPatternList = nEapp ⇔ F) ∧ (nPatternList = nEadd ⇔ F) ∧ (nPatternList = nE ⇔ F) ∧
  (nPatternList = nDtypeDecls ⇔ F) ∧ (nPatternList = nDtypeDecl ⇔ F) ∧ (nPatternList = nDtypeCons ⇔ F) ∧
  (nPatternList = nDecls ⇔ F) ∧ (nPatternList = nDecl ⇔ F) ∧ (nPatternList = nDconstructor ⇔ F) ∧
  (nPatternList = nDType ⇔ F) ∧ (nPatternList = nConstructorName ⇔ F) ∧ (nPatternList = nCompOps ⇔ F) ∧
  (nPatternList = nAndFDecls ⇔ F) ∧ (nPatternList = nAddOps ⇔ F) ∧ (nPattern = nPatternList ⇔ F) ∧
  (nPas = nPatternList ⇔ F) ∧ (nPapp = nPatternList ⇔ F) ∧ (nPType = nPatternList ⇔ F) ∧ (nPTbase = nPatternList ⇔ F) ∧
  (nPEsfx = nPatternList ⇔ F) ∧ (nPEs = nPatternList ⇔ F) ∧ (nPE = nPatternList ⇔ F) ∧ (nPConApp = nPatternList ⇔ F) ∧
  (nOptionalSignatureAscription = nPatternList ⇔ F) ∧ (nOptTypEqn = nPatternList ⇔ F) ∧ (nOpID = nPatternList ⇔ F) ∧
  (nNonETopLevelDecs = nPatternList ⇔ F) ∧ (nMultOps = nPatternList ⇔ F) ∧ (nModPath = nPatternList ⇔ F) ∧
  (nListOps = nPatternList ⇔ F) ∧ (nLetDecs = nPatternList ⇔ F) ∧ (nLetDec = nPatternList ⇔ F) ∧
  (nFQV = nPatternList ⇔ F) ∧ (nFDecl = nPatternList ⇔ F) ∧ (nEtyped = nPatternList ⇔ F) ∧
  (nEtuple = nPatternList ⇔ F) ∧ (nEseq = nPatternList ⇔ F) ∧ (nErel = nPatternList ⇔ F) ∧ (nEmult = nPatternList ⇔ F) ∧
  (nElogicOR = nPatternList ⇔ F) ∧ (nElogicAND = nPatternList ⇔ F) ∧ (nEliteral = nPatternList ⇔ F) ∧
  (nElistop = nPatternList ⇔ F) ∧ (nElist2 = nPatternList ⇔ F) ∧ (nElist1 = nPatternList ⇔ F) ∧
  (nEhandle = nPatternList ⇔ F) ∧ (nEcomp = nPatternList ⇔ F) ∧ (nEbefore = nPatternList ⇔ F) ∧
  (nEbase = nPatternList ⇔ F) ∧ (nEapp = nPatternList ⇔ F) ∧ (nEadd = nPatternList ⇔ F) ∧ (nE = nPatternList ⇔ F) ∧
  (nDtypeDecls = nPatternList ⇔ F) ∧ (nDtypeDecl = nPatternList ⇔ F) ∧ (nDtypeCons = nPatternList ⇔ F) ∧
  (nDecls = nPatternList ⇔ F) ∧ (nDecl = nPatternList ⇔ F) ∧ (nDconstructor = nPatternList ⇔ F) ∧
  (nDType = nPatternList ⇔ F) ∧ (nConstructorName = nPatternList ⇔ F) ∧ (nCompOps = nPatternList ⇔ F) ∧
  (nAndFDecls = nPatternList ⇔ F) ∧ (nAddOps = nPatternList ⇔ F) ∧ (nPattern = nPas ⇔ F) ∧ (nPattern = nPapp ⇔ F) ∧
  (nPattern = nPType ⇔ F) ∧ (nPattern = nPTbase ⇔ F) ∧ (nPattern = nPEsfx ⇔ F) ∧ (nPattern = nPEs ⇔ F) ∧
  (nPattern = nPE ⇔ F) ∧ (nPattern = nPConApp ⇔ F) ∧ (nPattern = nOptionalSignatureAscription ⇔ F) ∧
  (nPattern = nOptTypEqn ⇔ F) ∧ (nPattern = nOpID ⇔ F) ∧ (nPattern = nNonETopLevelDecs ⇔ F) ∧
  (nPattern = nMultOps ⇔ F) ∧ (nPattern = nModPath ⇔ F) ∧ (nPattern = nListOps ⇔ F) ∧ (nPattern = nLetDecs ⇔ F) ∧
  (nPattern = nLetDec ⇔ F) ∧ (nPattern = nFQV ⇔ F) ∧ (nPattern = nFDecl ⇔ F) ∧ (nPattern = nEtyped ⇔ F) ∧
  (nPattern = nEtuple ⇔ F) ∧ (nPattern = nEseq ⇔ F) ∧ (nPattern = nErel ⇔ F) ∧ (nPattern = nEmult ⇔ F) ∧
  (nPattern = nElogicOR ⇔ F) ∧ (nPattern = nElogicAND ⇔ F) ∧ (nPattern = nEliteral ⇔ F) ∧ (nPattern = nElistop ⇔ F) ∧
  (nPattern = nElist2 ⇔ F) ∧ (nPattern = nElist1 ⇔ F) ∧ (nPattern = nEhandle ⇔ F) ∧ (nPattern = nEcomp ⇔ F) ∧
  (nPattern = nEbefore ⇔ F) ∧ (nPattern = nEbase ⇔ F) ∧ (nPattern = nEapp ⇔ F) ∧ (nPattern = nEadd ⇔ F) ∧
  (nPattern = nE ⇔ F) ∧ (nPattern = nDtypeDecls ⇔ F) ∧ (nPattern = nDtypeDecl ⇔ F) ∧ (nPattern = nDtypeCons ⇔ F) ∧
  (nPattern = nDecls ⇔ F) ∧ (nPattern = nDecl ⇔ F) ∧ (nPattern = nDconstructor ⇔ F) ∧ (nPattern = nDType ⇔ F) ∧
  (nPattern = nConstructorName ⇔ F) ∧ (nPattern = nCompOps ⇔ F) ∧ (nPattern = nAndFDecls ⇔ F) ∧
  (nPattern = nAddOps ⇔ F) ∧ (nPas = nPattern ⇔ F) ∧ (nPapp = nPattern ⇔ F) ∧ (nPType = nPattern ⇔ F) ∧
  (nPTbase = nPattern ⇔ F) ∧ (nPEsfx = nPattern ⇔ F) ∧ (nPEs = nPattern ⇔ F) ∧ (nPE = nPattern ⇔ F) ∧
  (nPConApp = nPattern ⇔ F) ∧ (nOptionalSignatureAscription = nPattern ⇔ F) ∧ (nOptTypEqn = nPattern ⇔ F) ∧
  (nOpID = nPattern ⇔ F) ∧ (nNonETopLevelDecs = nPattern ⇔ F) ∧ (nMultOps = nPattern ⇔ F) ∧ (nModPath = nPattern ⇔ F) ∧
  (nListOps = nPattern ⇔ F) ∧ (nLetDecs = nPattern ⇔ F) ∧ (nLetDec = nPattern ⇔ F) ∧ (nFQV = nPattern ⇔ F) ∧
  (nFDecl = nPattern ⇔ F) ∧ (nEtyped = nPattern ⇔ F) ∧ (nEtuple = nPattern ⇔ F) ∧ (nEseq = nPattern ⇔ F) ∧
  (nErel = nPattern ⇔ F) ∧ (nEmult = nPattern ⇔ F) ∧ (nElogicOR = nPattern ⇔ F) ∧ (nElogicAND = nPattern ⇔ F) ∧
  (nEliteral = nPattern ⇔ F) ∧ (nElistop = nPattern ⇔ F) ∧ (nElist2 = nPattern ⇔ F) ∧ (nElist1 = nPattern ⇔ F) ∧
  (nEhandle = nPattern ⇔ F) ∧ (nEcomp = nPattern ⇔ F) ∧ (nEbefore = nPattern ⇔ F) ∧ (nEbase = nPattern ⇔ F) ∧
  (nEapp = nPattern ⇔ F) ∧ (nEadd = nPattern ⇔ F) ∧ (nE = nPattern ⇔ F) ∧ (nDtypeDecls = nPattern ⇔ F) ∧
  (nDtypeDecl = nPattern ⇔ F) ∧ (nDtypeCons = nPattern ⇔ F) ∧ (nDecls = nPattern ⇔ F) ∧ (nDecl = nPattern ⇔ F) ∧
  (nDconstructor = nPattern ⇔ F) ∧ (nDType = nPattern ⇔ F) ∧ (nConstructorName = nPattern ⇔ F) ∧
  (nCompOps = nPattern ⇔ F) ∧ (nAndFDecls = nPattern ⇔ F) ∧ (nAddOps = nPattern ⇔ F) ∧ (nPas = nPapp ⇔ F) ∧
  (nPas = nPType ⇔ F) ∧ (nPas = nPTbase ⇔ F) ∧ (nPas = nPEsfx ⇔ F) ∧ (nPas = nPEs ⇔ F) ∧ (nPas = nPE ⇔ F) ∧
  (nPas = nPConApp ⇔ F) ∧ (nPas = nOptionalSignatureAscription ⇔ F) ∧ (nPas = nOptTypEqn ⇔ F) ∧ (nPas = nOpID ⇔ F) ∧
  (nPas = nNonETopLevelDecs ⇔ F) ∧ (nPas = nMultOps ⇔ F) ∧ (nPas = nModPath ⇔ F) ∧ (nPas = nListOps ⇔ F) ∧
  (nPas = nLetDecs ⇔ F) ∧ (nPas = nLetDec ⇔ F) ∧ (nPas = nFQV ⇔ F) ∧ (nPas = nFDecl ⇔ F) ∧ (nPas = nEtyped ⇔ F) ∧
  (nPas = nEtuple ⇔ F) ∧ (nPas = nEseq ⇔ F) ∧ (nPas = nErel ⇔ F) ∧ (nPas = nEmult ⇔ F) ∧ (nPas = nElogicOR ⇔ F) ∧
  (nPas = nElogicAND ⇔ F) ∧ (nPas = nEliteral ⇔ F) ∧ (nPas = nElistop ⇔ F) ∧ (nPas = nElist2 ⇔ F) ∧
  (nPas = nElist1 ⇔ F) ∧ (nPas = nEhandle ⇔ F) ∧ (nPas = nEcomp ⇔ F) ∧ (nPas = nEbefore ⇔ F) ∧ (nPas = nEbase ⇔ F) ∧
  (nPas = nEapp ⇔ F) ∧ (nPas = nEadd ⇔ F) ∧ (nPas = nE ⇔ F) ∧ (nPas = nDtypeDecls ⇔ F) ∧ (nPas = nDtypeDecl ⇔ F) ∧
  (nPas = nDtypeCons ⇔ F) ∧ (nPas = nDecls ⇔ F) ∧ (nPas = nDecl ⇔ F) ∧ (nPas = nDconstructor ⇔ F) ∧
  (nPas = nDType ⇔ F) ∧ (nPas = nConstructorName ⇔ F) ∧ (nPas = nCompOps ⇔ F) ∧ (nPas = nAndFDecls ⇔ F) ∧
  (nPas = nAddOps ⇔ F) ∧ (nPapp = nPas ⇔ F) ∧ (nPType = nPas ⇔ F) ∧ (nPTbase = nPas ⇔ F) ∧ (nPEsfx = nPas ⇔ F) ∧
  (nPEs = nPas ⇔ F) ∧ (nPE = nPas ⇔ F) ∧ (nPConApp = nPas ⇔ F) ∧ (nOptionalSignatureAscription = nPas ⇔ F) ∧
  (nOptTypEqn = nPas ⇔ F) ∧ (nOpID = nPas ⇔ F) ∧ (nNonETopLevelDecs = nPas ⇔ F) ∧ (nMultOps = nPas ⇔ F) ∧
  (nModPath = nPas ⇔ F) ∧ (nListOps = nPas ⇔ F) ∧ (nLetDecs = nPas ⇔ F) ∧ (nLetDec = nPas ⇔ F) ∧ (nFQV = nPas ⇔ F) ∧
  (nFDecl = nPas ⇔ F) ∧ (nEtyped = nPas ⇔ F) ∧ (nEtuple = nPas ⇔ F) ∧ (nEseq = nPas ⇔ F) ∧ (nErel = nPas ⇔ F) ∧
  (nEmult = nPas ⇔ F) ∧ (nElogicOR = nPas ⇔ F) ∧ (nElogicAND = nPas ⇔ F) ∧ (nEliteral = nPas ⇔ F) ∧
  (nElistop = nPas ⇔ F) ∧ (nElist2 = nPas ⇔ F) ∧ (nElist1 = nPas ⇔ F) ∧ (nEhandle = nPas ⇔ F) ∧ (nEcomp = nPas ⇔ F) ∧
  (nEbefore = nPas ⇔ F) ∧ (nEbase = nPas ⇔ F) ∧ (nEapp = nPas ⇔ F) ∧ (nEadd = nPas ⇔ F) ∧ (nE = nPas ⇔ F) ∧
  (nDtypeDecls = nPas ⇔ F) ∧ (nDtypeDecl = nPas ⇔ F) ∧ (nDtypeCons = nPas ⇔ F) ∧ (nDecls = nPas ⇔ F) ∧
  (nDecl = nPas ⇔ F) ∧ (nDconstructor = nPas ⇔ F) ∧ (nDType = nPas ⇔ F) ∧ (nConstructorName = nPas ⇔ F) ∧
  (nCompOps = nPas ⇔ F) ∧ (nAndFDecls = nPas ⇔ F) ∧ (nAddOps = nPas ⇔ F) ∧ (nPapp = nPType ⇔ F) ∧
  (nPapp = nPTbase ⇔ F) ∧ (nPapp = nPEsfx ⇔ F) ∧ (nPapp = nPEs ⇔ F) ∧ (nPapp = nPE ⇔ F) ∧ (nPapp = nPConApp ⇔ F) ∧
  (nPapp = nOptionalSignatureAscription ⇔ F) ∧ (nPapp = nOptTypEqn ⇔ F) ∧ (nPapp = nOpID ⇔ F) ∧
  (nPapp = nNonETopLevelDecs ⇔ F) ∧ (nPapp = nMultOps ⇔ F) ∧ (nPapp = nModPath ⇔ F) ∧ (nPapp = nListOps ⇔ F) ∧
  (nPapp = nLetDecs ⇔ F) ∧ (nPapp = nLetDec ⇔ F) ∧ (nPapp = nFQV ⇔ F) ∧ (nPapp = nFDecl ⇔ F) ∧ (nPapp = nEtyped ⇔ F) ∧
  (nPapp = nEtuple ⇔ F) ∧ (nPapp = nEseq ⇔ F) ∧ (nPapp = nErel ⇔ F) ∧ (nPapp = nEmult ⇔ F) ∧ (nPapp = nElogicOR ⇔ F) ∧
  (nPapp = nElogicAND ⇔ F) ∧ (nPapp = nEliteral ⇔ F) ∧ (nPapp = nElistop ⇔ F) ∧ (nPapp = nElist2 ⇔ F) ∧
  (nPapp = nElist1 ⇔ F) ∧ (nPapp = nEhandle ⇔ F) ∧ (nPapp = nEcomp ⇔ F) ∧ (nPapp = nEbefore ⇔ F) ∧
  (nPapp = nEbase ⇔ F) ∧ (nPapp = nEapp ⇔ F) ∧ (nPapp = nEadd ⇔ F) ∧ (nPapp = nE ⇔ F) ∧ (nPapp = nDtypeDecls ⇔ F) ∧
  (nPapp = nDtypeDecl ⇔ F) ∧ (nPapp = nDtypeCons ⇔ F) ∧ (nPapp = nDecls ⇔ F) ∧ (nPapp = nDecl ⇔ F) ∧
  (nPapp = nDconstructor ⇔ F) ∧ (nPapp = nDType ⇔ F) ∧ (nPapp = nConstructorName ⇔ F) ∧ (nPapp = nCompOps ⇔ F) ∧
  (nPapp = nAndFDecls ⇔ F) ∧ (nPapp = nAddOps ⇔ F) ∧ (nPType = nPapp ⇔ F) ∧ (nPTbase = nPapp ⇔ F) ∧
  (nPEsfx = nPapp ⇔ F) ∧ (nPEs = nPapp ⇔ F) ∧ (nPE = nPapp ⇔ F) ∧ (nPConApp = nPapp ⇔ F) ∧
  (nOptionalSignatureAscription = nPapp ⇔ F) ∧ (nOptTypEqn = nPapp ⇔ F) ∧ (nOpID = nPapp ⇔ F) ∧
  (nNonETopLevelDecs = nPapp ⇔ F) ∧ (nMultOps = nPapp ⇔ F) ∧ (nModPath = nPapp ⇔ F) ∧ (nListOps = nPapp ⇔ F) ∧
  (nLetDecs = nPapp ⇔ F) ∧ (nLetDec = nPapp ⇔ F) ∧ (nFQV = nPapp ⇔ F) ∧ (nFDecl = nPapp ⇔ F) ∧ (nEtyped = nPapp ⇔ F) ∧
  (nEtuple = nPapp ⇔ F) ∧ (nEseq = nPapp ⇔ F) ∧ (nErel = nPapp ⇔ F) ∧ (nEmult = nPapp ⇔ F) ∧ (nElogicOR = nPapp ⇔ F) ∧
  (nElogicAND = nPapp ⇔ F) ∧ (nEliteral = nPapp ⇔ F) ∧ (nElistop = nPapp ⇔ F) ∧ (nElist2 = nPapp ⇔ F) ∧
  (nElist1 = nPapp ⇔ F) ∧ (nEhandle = nPapp ⇔ F) ∧ (nEcomp = nPapp ⇔ F) ∧ (nEbefore = nPapp ⇔ F) ∧
  (nEbase = nPapp ⇔ F) ∧ (nEapp = nPapp ⇔ F) ∧ (nEadd = nPapp ⇔ F) ∧ (nE = nPapp ⇔ F) ∧ (nDtypeDecls = nPapp ⇔ F) ∧
  (nDtypeDecl = nPapp ⇔ F) ∧ (nDtypeCons = nPapp ⇔ F) ∧ (nDecls = nPapp ⇔ F) ∧ (nDecl = nPapp ⇔ F) ∧
  (nDconstructor = nPapp ⇔ F) ∧ (nDType = nPapp ⇔ F) ∧ (nConstructorName = nPapp ⇔ F) ∧ (nCompOps = nPapp ⇔ F) ∧
  (nAndFDecls = nPapp ⇔ F) ∧ (nAddOps = nPapp ⇔ F) ∧ (nPType = nPTbase ⇔ F) ∧ (nPType = nPEsfx ⇔ F) ∧
  (nPType = nPEs ⇔ F) ∧ (nPType = nPE ⇔ F) ∧ (nPType = nPConApp ⇔ F) ∧ (nPType = nOptionalSignatureAscription ⇔ F) ∧
  (nPType = nOptTypEqn ⇔ F) ∧ (nPType = nOpID ⇔ F) ∧ (nPType = nNonETopLevelDecs ⇔ F) ∧ (nPType = nMultOps ⇔ F) ∧
  (nPType = nModPath ⇔ F) ∧ (nPType = nListOps ⇔ F) ∧ (nPType = nLetDecs ⇔ F) ∧ (nPType = nLetDec ⇔ F) ∧
  (nPType = nFQV ⇔ F) ∧ (nPType = nFDecl ⇔ F) ∧ (nPType = nEtyped ⇔ F) ∧ (nPType = nEtuple ⇔ F) ∧ (nPType = nEseq ⇔ F) ∧
  (nPType = nErel ⇔ F) ∧ (nPType = nEmult ⇔ F) ∧ (nPType = nElogicOR ⇔ F) ∧ (nPType = nElogicAND ⇔ F) ∧
  (nPType = nEliteral ⇔ F) ∧ (nPType = nElistop ⇔ F) ∧ (nPType = nElist2 ⇔ F) ∧ (nPType = nElist1 ⇔ F) ∧
  (nPType = nEhandle ⇔ F) ∧ (nPType = nEcomp ⇔ F) ∧ (nPType = nEbefore ⇔ F) ∧ (nPType = nEbase ⇔ F) ∧
  (nPType = nEapp ⇔ F) ∧ (nPType = nEadd ⇔ F) ∧ (nPType = nE ⇔ F) ∧ (nPType = nDtypeDecls ⇔ F) ∧
  (nPType = nDtypeDecl ⇔ F) ∧ (nPType = nDtypeCons ⇔ F) ∧ (nPType = nDecls ⇔ F) ∧ (nPType = nDecl ⇔ F) ∧
  (nPType = nDconstructor ⇔ F) ∧ (nPType = nDType ⇔ F) ∧ (nPType = nConstructorName ⇔ F) ∧ (nPType = nCompOps ⇔ F) ∧
  (nPType = nAndFDecls ⇔ F) ∧ (nPType = nAddOps ⇔ F) ∧ (nPTbase = nPType ⇔ F) ∧ (nPEsfx = nPType ⇔ F) ∧
  (nPEs = nPType ⇔ F) ∧ (nPE = nPType ⇔ F) ∧ (nPConApp = nPType ⇔ F) ∧ (nOptionalSignatureAscription = nPType ⇔ F) ∧
  (nOptTypEqn = nPType ⇔ F) ∧ (nOpID = nPType ⇔ F) ∧ (nNonETopLevelDecs = nPType ⇔ F) ∧ (nMultOps = nPType ⇔ F) ∧
  (nModPath = nPType ⇔ F) ∧ (nListOps = nPType ⇔ F) ∧ (nLetDecs = nPType ⇔ F) ∧ (nLetDec = nPType ⇔ F) ∧
  (nFQV = nPType ⇔ F) ∧ (nFDecl = nPType ⇔ F) ∧ (nEtyped = nPType ⇔ F) ∧ (nEtuple = nPType ⇔ F) ∧ (nEseq = nPType ⇔ F) ∧
  (nErel = nPType ⇔ F) ∧ (nEmult = nPType ⇔ F) ∧ (nElogicOR = nPType ⇔ F) ∧ (nElogicAND = nPType ⇔ F) ∧
  (nEliteral = nPType ⇔ F) ∧ (nElistop = nPType ⇔ F) ∧ (nElist2 = nPType ⇔ F) ∧ (nElist1 = nPType ⇔ F) ∧
  (nEhandle = nPType ⇔ F) ∧ (nEcomp = nPType ⇔ F) ∧ (nEbefore = nPType ⇔ F) ∧ (nEbase = nPType ⇔ F) ∧
  (nEapp = nPType ⇔ F) ∧ (nEadd = nPType ⇔ F) ∧ (nE = nPType ⇔ F) ∧ (nDtypeDecls = nPType ⇔ F) ∧
  (nDtypeDecl = nPType ⇔ F) ∧ (nDtypeCons = nPType ⇔ F) ∧ (nDecls = nPType ⇔ F) ∧ (nDecl = nPType ⇔ F) ∧
  (nDconstructor = nPType ⇔ F) ∧ (nDType = nPType ⇔ F) ∧ (nConstructorName = nPType ⇔ F) ∧ (nCompOps = nPType ⇔ F) ∧
  (nAndFDecls = nPType ⇔ F) ∧ (nAddOps = nPType ⇔ F) ∧ (nPTbase = nPEsfx ⇔ F) ∧ (nPTbase = nPEs ⇔ F) ∧
  (nPTbase = nPE ⇔ F) ∧ (nPTbase = nPConApp ⇔ F) ∧ (nPTbase = nOptionalSignatureAscription ⇔ F) ∧
  (nPTbase = nOptTypEqn ⇔ F) ∧ (nPTbase = nOpID ⇔ F) ∧ (nPTbase = nNonETopLevelDecs ⇔ F) ∧ (nPTbase = nMultOps ⇔ F) ∧
  (nPTbase = nModPath ⇔ F) ∧ (nPTbase = nListOps ⇔ F) ∧ (nPTbase = nLetDecs ⇔ F) ∧ (nPTbase = nLetDec ⇔ F) ∧
  (nPTbase = nFQV ⇔ F) ∧ (nPTbase = nFDecl ⇔ F) ∧ (nPTbase = nEtyped ⇔ F) ∧ (nPTbase = nEtuple ⇔ F) ∧
  (nPTbase = nEseq ⇔ F) ∧ (nPTbase = nErel ⇔ F) ∧ (nPTbase = nEmult ⇔ F) ∧ (nPTbase = nElogicOR ⇔ F) ∧
  (nPTbase = nElogicAND ⇔ F) ∧ (nPTbase = nEliteral ⇔ F) ∧ (nPTbase = nElistop ⇔ F) ∧ (nPTbase = nElist2 ⇔ F) ∧
  (nPTbase = nElist1 ⇔ F) ∧ (nPTbase = nEhandle ⇔ F) ∧ (nPTbase = nEcomp ⇔ F) ∧ (nPTbase = nEbefore ⇔ F) ∧
  (nPTbase = nEbase ⇔ F) ∧ (nPTbase = nEapp ⇔ F) ∧ (nPTbase = nEadd ⇔ F) ∧ (nPTbase = nE ⇔ F) ∧
  (nPTbase = nDtypeDecls ⇔ F) ∧ (nPTbase = nDtypeDecl ⇔ F) ∧ (nPTbase = nDtypeCons ⇔ F) ∧ (nPTbase = nDecls ⇔ F) ∧
  (nPTbase = nDecl ⇔ F) ∧ (nPTbase = nDconstructor ⇔ F) ∧ (nPTbase = nDType ⇔ F) ∧ (nPTbase = nConstructorName ⇔ F) ∧
  (nPTbase = nCompOps ⇔ F) ∧ (nPTbase = nAndFDecls ⇔ F) ∧ (nPTbase = nAddOps ⇔ F) ∧ (nPEsfx = nPTbase ⇔ F) ∧
  (nPEs = nPTbase ⇔ F) ∧ (nPE = nPTbase ⇔ F) ∧ (nPConApp = nPTbase ⇔ F) ∧ (nOptionalSignatureAscription = nPTbase ⇔ F) ∧
  (nOptTypEqn = nPTbase ⇔ F) ∧ (nOpID = nPTbase ⇔ F) ∧ (nNonETopLevelDecs = nPTbase ⇔ F) ∧ (nMultOps = nPTbase ⇔ F) ∧
  (nModPath = nPTbase ⇔ F) ∧ (nListOps = nPTbase ⇔ F) ∧ (nLetDecs = nPTbase ⇔ F) ∧ (nLetDec = nPTbase ⇔ F) ∧
  (nFQV = nPTbase ⇔ F) ∧ (nFDecl = nPTbase ⇔ F) ∧ (nEtyped = nPTbase ⇔ F) ∧ (nEtuple = nPTbase ⇔ F) ∧
  (nEseq = nPTbase ⇔ F) ∧ (nErel = nPTbase ⇔ F) ∧ (nEmult = nPTbase ⇔ F) ∧ (nElogicOR = nPTbase ⇔ F) ∧
  (nElogicAND = nPTbase ⇔ F) ∧ (nEliteral = nPTbase ⇔ F) ∧ (nElistop = nPTbase ⇔ F) ∧ (nElist2 = nPTbase ⇔ F) ∧
  (nElist1 = nPTbase ⇔ F) ∧ (nEhandle = nPTbase ⇔ F) ∧ (nEcomp = nPTbase ⇔ F) ∧ (nEbefore = nPTbase ⇔ F) ∧
  (nEbase = nPTbase ⇔ F) ∧ (nEapp = nPTbase ⇔ F) ∧ (nEadd = nPTbase ⇔ F) ∧ (nE = nPTbase ⇔ F) ∧
  (nDtypeDecls = nPTbase ⇔ F) ∧ (nDtypeDecl = nPTbase ⇔ F) ∧ (nDtypeCons = nPTbase ⇔ F) ∧ (nDecls = nPTbase ⇔ F) ∧
  (nDecl = nPTbase ⇔ F) ∧ (nDconstructor = nPTbase ⇔ F) ∧ (nDType = nPTbase ⇔ F) ∧ (nConstructorName = nPTbase ⇔ F) ∧
  (nCompOps = nPTbase ⇔ F) ∧ (nAndFDecls = nPTbase ⇔ F) ∧ (nAddOps = nPTbase ⇔ F) ∧ (nPEsfx = nPEs ⇔ F) ∧
  (nPEsfx = nPE ⇔ F) ∧ (nPEsfx = nPConApp ⇔ F) ∧ (nPEsfx = nOptionalSignatureAscription ⇔ F) ∧
  (nPEsfx = nOptTypEqn ⇔ F) ∧ (nPEsfx = nOpID ⇔ F) ∧ (nPEsfx = nNonETopLevelDecs ⇔ F) ∧ (nPEsfx = nMultOps ⇔ F) ∧
  (nPEsfx = nModPath ⇔ F) ∧ (nPEsfx = nListOps ⇔ F) ∧ (nPEsfx = nLetDecs ⇔ F) ∧ (nPEsfx = nLetDec ⇔ F) ∧
  (nPEsfx = nFQV ⇔ F) ∧ (nPEsfx = nFDecl ⇔ F) ∧ (nPEsfx = nEtyped ⇔ F) ∧ (nPEsfx = nEtuple ⇔ F) ∧ (nPEsfx = nEseq ⇔ F) ∧
  (nPEsfx = nErel ⇔ F) ∧ (nPEsfx = nEmult ⇔ F) ∧ (nPEsfx = nElogicOR ⇔ F) ∧ (nPEsfx = nElogicAND ⇔ F) ∧
  (nPEsfx = nEliteral ⇔ F) ∧ (nPEsfx = nElistop ⇔ F) ∧ (nPEsfx = nElist2 ⇔ F) ∧ (nPEsfx = nElist1 ⇔ F) ∧
  (nPEsfx = nEhandle ⇔ F) ∧ (nPEsfx = nEcomp ⇔ F) ∧ (nPEsfx = nEbefore ⇔ F) ∧ (nPEsfx = nEbase ⇔ F) ∧
  (nPEsfx = nEapp ⇔ F) ∧ (nPEsfx = nEadd ⇔ F) ∧ (nPEsfx = nE ⇔ F) ∧ (nPEsfx = nDtypeDecls ⇔ F) ∧
  (nPEsfx = nDtypeDecl ⇔ F) ∧ (nPEsfx = nDtypeCons ⇔ F) ∧ (nPEsfx = nDecls ⇔ F) ∧ (nPEsfx = nDecl ⇔ F) ∧
  (nPEsfx = nDconstructor ⇔ F) ∧ (nPEsfx = nDType ⇔ F) ∧ (nPEsfx = nConstructorName ⇔ F) ∧ (nPEsfx = nCompOps ⇔ F) ∧
  (nPEsfx = nAndFDecls ⇔ F) ∧ (nPEsfx = nAddOps ⇔ F) ∧ (nPEs = nPEsfx ⇔ F) ∧ (nPE = nPEsfx ⇔ F) ∧
  (nPConApp = nPEsfx ⇔ F) ∧ (nOptionalSignatureAscription = nPEsfx ⇔ F) ∧ (nOptTypEqn = nPEsfx ⇔ F) ∧
  (nOpID = nPEsfx ⇔ F) ∧ (nNonETopLevelDecs = nPEsfx ⇔ F) ∧ (nMultOps = nPEsfx ⇔ F) ∧ (nModPath = nPEsfx ⇔ F) ∧
  (nListOps = nPEsfx ⇔ F) ∧ (nLetDecs = nPEsfx ⇔ F) ∧ (nLetDec = nPEsfx ⇔ F) ∧ (nFQV = nPEsfx ⇔ F) ∧
  (nFDecl = nPEsfx ⇔ F) ∧ (nEtyped = nPEsfx ⇔ F) ∧ (nEtuple = nPEsfx ⇔ F) ∧ (nEseq = nPEsfx ⇔ F) ∧
  (nErel = nPEsfx ⇔ F) ∧ (nEmult = nPEsfx ⇔ F) ∧ (nElogicOR = nPEsfx ⇔ F) ∧ (nElogicAND = nPEsfx ⇔ F) ∧
  (nEliteral = nPEsfx ⇔ F) ∧ (nElistop = nPEsfx ⇔ F) ∧ (nElist2 = nPEsfx ⇔ F) ∧ (nElist1 = nPEsfx ⇔ F) ∧
  (nEhandle = nPEsfx ⇔ F) ∧ (nEcomp = nPEsfx ⇔ F) ∧ (nEbefore = nPEsfx ⇔ F) ∧ (nEbase = nPEsfx ⇔ F) ∧
  (nEapp = nPEsfx ⇔ F) ∧ (nEadd = nPEsfx ⇔ F) ∧ (nE = nPEsfx ⇔ F) ∧ (nDtypeDecls = nPEsfx ⇔ F) ∧
  (nDtypeDecl = nPEsfx ⇔ F) ∧ (nDtypeCons = nPEsfx ⇔ F) ∧ (nDecls = nPEsfx ⇔ F) ∧ (nDecl = nPEsfx ⇔ F) ∧
  (nDconstructor = nPEsfx ⇔ F) ∧ (nDType = nPEsfx ⇔ F) ∧ (nConstructorName = nPEsfx ⇔ F) ∧ (nCompOps = nPEsfx ⇔ F) ∧
  (nAndFDecls = nPEsfx ⇔ F) ∧ (nAddOps = nPEsfx ⇔ F) ∧ (nPEs = nPE ⇔ F) ∧ (nPEs = nPConApp ⇔ F) ∧
  (nPEs = nOptionalSignatureAscription ⇔ F) ∧ (nPEs = nOptTypEqn ⇔ F) ∧ (nPEs = nOpID ⇔ F) ∧
  (nPEs = nNonETopLevelDecs ⇔ F) ∧ (nPEs = nMultOps ⇔ F) ∧ (nPEs = nModPath ⇔ F) ∧ (nPEs = nListOps ⇔ F) ∧
  (nPEs = nLetDecs ⇔ F) ∧ (nPEs = nLetDec ⇔ F) ∧ (nPEs = nFQV ⇔ F) ∧ (nPEs = nFDecl ⇔ F) ∧ (nPEs = nEtyped ⇔ F) ∧
  (nPEs = nEtuple ⇔ F) ∧ (nPEs = nEseq ⇔ F) ∧ (nPEs = nErel ⇔ F) ∧ (nPEs = nEmult ⇔ F) ∧ (nPEs = nElogicOR ⇔ F) ∧
  (nPEs = nElogicAND ⇔ F) ∧ (nPEs = nEliteral ⇔ F) ∧ (nPEs = nElistop ⇔ F) ∧ (nPEs = nElist2 ⇔ F) ∧
  (nPEs = nElist1 ⇔ F) ∧ (nPEs = nEhandle ⇔ F) ∧ (nPEs = nEcomp ⇔ F) ∧ (nPEs = nEbefore ⇔ F) ∧ (nPEs = nEbase ⇔ F) ∧
  (nPEs = nEapp ⇔ F) ∧ (nPEs = nEadd ⇔ F) ∧ (nPEs = nE ⇔ F) ∧ (nPEs = nDtypeDecls ⇔ F) ∧ (nPEs = nDtypeDecl ⇔ F) ∧
  (nPEs = nDtypeCons ⇔ F) ∧ (nPEs = nDecls ⇔ F) ∧ (nPEs = nDecl ⇔ F) ∧ (nPEs = nDconstructor ⇔ F) ∧
  (nPEs = nDType ⇔ F) ∧ (nPEs = nConstructorName ⇔ F) ∧ (nPEs = nCompOps ⇔ F) ∧ (nPEs = nAndFDecls ⇔ F) ∧
  (nPEs = nAddOps ⇔ F) ∧ (nPE = nPEs ⇔ F) ∧ (nPConApp = nPEs ⇔ F) ∧ (nOptionalSignatureAscription = nPEs ⇔ F) ∧
  (nOptTypEqn = nPEs ⇔ F) ∧ (nOpID = nPEs ⇔ F) ∧ (nNonETopLevelDecs = nPEs ⇔ F) ∧ (nMultOps = nPEs ⇔ F) ∧
  (nModPath = nPEs ⇔ F) ∧ (nListOps = nPEs ⇔ F) ∧ (nLetDecs = nPEs ⇔ F) ∧ (nLetDec = nPEs ⇔ F) ∧ (nFQV = nPEs ⇔ F) ∧
  (nFDecl = nPEs ⇔ F) ∧ (nEtyped = nPEs ⇔ F) ∧ (nEtuple = nPEs ⇔ F) ∧ (nEseq = nPEs ⇔ F) ∧ (nErel = nPEs ⇔ F) ∧
  (nEmult = nPEs ⇔ F) ∧ (nElogicOR = nPEs ⇔ F) ∧ (nElogicAND = nPEs ⇔ F) ∧ (nEliteral = nPEs ⇔ F) ∧
  (nElistop = nPEs ⇔ F) ∧ (nElist2 = nPEs ⇔ F) ∧ (nElist1 = nPEs ⇔ F) ∧ (nEhandle = nPEs ⇔ F) ∧ (nEcomp = nPEs ⇔ F) ∧
  (nEbefore = nPEs ⇔ F) ∧ (nEbase = nPEs ⇔ F) ∧ (nEapp = nPEs ⇔ F) ∧ (nEadd = nPEs ⇔ F) ∧ (nE = nPEs ⇔ F) ∧
  (nDtypeDecls = nPEs ⇔ F) ∧ (nDtypeDecl = nPEs ⇔ F) ∧ (nDtypeCons = nPEs ⇔ F) ∧ (nDecls = nPEs ⇔ F) ∧
  (nDecl = nPEs ⇔ F) ∧ (nDconstructor = nPEs ⇔ F) ∧ (nDType = nPEs ⇔ F) ∧ (nConstructorName = nPEs ⇔ F) ∧
  (nCompOps = nPEs ⇔ F) ∧ (nAndFDecls = nPEs ⇔ F) ∧ (nAddOps = nPEs ⇔ F) ∧ (nPE = nPConApp ⇔ F) ∧
  (nPE = nOptionalSignatureAscription ⇔ F) ∧ (nPE = nOptTypEqn ⇔ F) ∧ (nPE = nOpID ⇔ F) ∧
  (nPE = nNonETopLevelDecs ⇔ F) ∧ (nPE = nMultOps ⇔ F) ∧ (nPE = nModPath ⇔ F) ∧ (nPE = nListOps ⇔ F) ∧
  (nPE = nLetDecs ⇔ F) ∧ (nPE = nLetDec ⇔ F) ∧ (nPE = nFQV ⇔ F) ∧ (nPE = nFDecl ⇔ F) ∧ (nPE = nEtyped ⇔ F) ∧
  (nPE = nEtuple ⇔ F) ∧ (nPE = nEseq ⇔ F) ∧ (nPE = nErel ⇔ F) ∧ (nPE = nEmult ⇔ F) ∧ (nPE = nElogicOR ⇔ F) ∧
  (nPE = nElogicAND ⇔ F) ∧ (nPE = nEliteral ⇔ F) ∧ (nPE = nElistop ⇔ F) ∧ (nPE = nElist2 ⇔ F) ∧ (nPE = nElist1 ⇔ F) ∧
  (nPE = nEhandle ⇔ F) ∧ (nPE = nEcomp ⇔ F) ∧ (nPE = nEbefore ⇔ F) ∧ (nPE = nEbase ⇔ F) ∧ (nPE = nEapp ⇔ F) ∧
  (nPE = nEadd ⇔ F) ∧ (nPE = nE ⇔ F) ∧ (nPE = nDtypeDecls ⇔ F) ∧ (nPE = nDtypeDecl ⇔ F) ∧ (nPE = nDtypeCons ⇔ F) ∧
  (nPE = nDecls ⇔ F) ∧ (nPE = nDecl ⇔ F) ∧ (nPE = nDconstructor ⇔ F) ∧ (nPE = nDType ⇔ F) ∧
  (nPE = nConstructorName ⇔ F) ∧ (nPE = nCompOps ⇔ F) ∧ (nPE = nAndFDecls ⇔ F) ∧ (nPE = nAddOps ⇔ F) ∧
  (nPConApp = nPE ⇔ F) ∧ (nOptionalSignatureAscription = nPE ⇔ F) ∧ (nOptTypEqn = nPE ⇔ F) ∧ (nOpID = nPE ⇔ F) ∧
  (nNonETopLevelDecs = nPE ⇔ F) ∧ (nMultOps = nPE ⇔ F) ∧ (nModPath = nPE ⇔ F) ∧ (nListOps = nPE ⇔ F) ∧
  (nLetDecs = nPE ⇔ F) ∧ (nLetDec = nPE ⇔ F) ∧ (nFQV = nPE ⇔ F) ∧ (nFDecl = nPE ⇔ F) ∧ (nEtyped = nPE ⇔ F) ∧
  (nEtuple = nPE ⇔ F) ∧ (nEseq = nPE ⇔ F) ∧ (nErel = nPE ⇔ F) ∧ (nEmult = nPE ⇔ F) ∧ (nElogicOR = nPE ⇔ F) ∧
  (nElogicAND = nPE ⇔ F) ∧ (nEliteral = nPE ⇔ F) ∧ (nElistop = nPE ⇔ F) ∧ (nElist2 = nPE ⇔ F) ∧ (nElist1 = nPE ⇔ F) ∧
  (nEhandle = nPE ⇔ F) ∧ (nEcomp = nPE ⇔ F) ∧ (nEbefore = nPE ⇔ F) ∧ (nEbase = nPE ⇔ F) ∧ (nEapp = nPE ⇔ F) ∧
  (nEadd = nPE ⇔ F) ∧ (nE = nPE ⇔ F) ∧ (nDtypeDecls = nPE ⇔ F) ∧ (nDtypeDecl = nPE ⇔ F) ∧ (nDtypeCons = nPE ⇔ F) ∧
  (nDecls = nPE ⇔ F) ∧ (nDecl = nPE ⇔ F) ∧ (nDconstructor = nPE ⇔ F) ∧ (nDType = nPE ⇔ F) ∧
  (nConstructorName = nPE ⇔ F) ∧ (nCompOps = nPE ⇔ F) ∧ (nAndFDecls = nPE ⇔ F) ∧ (nAddOps = nPE ⇔ F) ∧
  (nPConApp = nOptionalSignatureAscription ⇔ F) ∧ (nPConApp = nOptTypEqn ⇔ F) ∧ (nPConApp = nOpID ⇔ F) ∧
  (nPConApp = nNonETopLevelDecs ⇔ F) ∧ (nPConApp = nMultOps ⇔ F) ∧ (nPConApp = nModPath ⇔ F) ∧
  (nPConApp = nListOps ⇔ F) ∧ (nPConApp = nLetDecs ⇔ F) ∧ (nPConApp = nLetDec ⇔ F) ∧ (nPConApp = nFQV ⇔ F) ∧
  (nPConApp = nFDecl ⇔ F) ∧ (nPConApp = nEtyped ⇔ F) ∧ (nPConApp = nEtuple ⇔ F) ∧ (nPConApp = nEseq ⇔ F) ∧
  (nPConApp = nErel ⇔ F) ∧ (nPConApp = nEmult ⇔ F) ∧ (nPConApp = nElogicOR ⇔ F) ∧ (nPConApp = nElogicAND ⇔ F) ∧
  (nPConApp = nEliteral ⇔ F) ∧ (nPConApp = nElistop ⇔ F) ∧ (nPConApp = nElist2 ⇔ F) ∧ (nPConApp = nElist1 ⇔ F) ∧
  (nPConApp = nEhandle ⇔ F) ∧ (nPConApp = nEcomp ⇔ F) ∧ (nPConApp = nEbefore ⇔ F) ∧ (nPConApp = nEbase ⇔ F) ∧
  (nPConApp = nEapp ⇔ F) ∧ (nPConApp = nEadd ⇔ F) ∧ (nPConApp = nE ⇔ F) ∧ (nPConApp = nDtypeDecls ⇔ F) ∧
  (nPConApp = nDtypeDecl ⇔ F) ∧ (nPConApp = nDtypeCons ⇔ F) ∧ (nPConApp = nDecls ⇔ F) ∧ (nPConApp = nDecl ⇔ F) ∧
  (nPConApp = nDconstructor ⇔ F) ∧ (nPConApp = nDType ⇔ F) ∧ (nPConApp = nConstructorName ⇔ F) ∧
  (nPConApp = nCompOps ⇔ F) ∧ (nPConApp = nAndFDecls ⇔ F) ∧ (nPConApp = nAddOps ⇔ F) ∧
  (nOptionalSignatureAscription = nPConApp ⇔ F) ∧ (nOptTypEqn = nPConApp ⇔ F) ∧ (nOpID = nPConApp ⇔ F) ∧
  (nNonETopLevelDecs = nPConApp ⇔ F) ∧ (nMultOps = nPConApp ⇔ F) ∧ (nModPath = nPConApp ⇔ F) ∧
  (nListOps = nPConApp ⇔ F) ∧ (nLetDecs = nPConApp ⇔ F) ∧ (nLetDec = nPConApp ⇔ F) ∧ (nFQV = nPConApp ⇔ F) ∧
  (nFDecl = nPConApp ⇔ F) ∧ (nEtyped = nPConApp ⇔ F) ∧ (nEtuple = nPConApp ⇔ F) ∧ (nEseq = nPConApp ⇔ F) ∧
  (nErel = nPConApp ⇔ F) ∧ (nEmult = nPConApp ⇔ F) ∧ (nElogicOR = nPConApp ⇔ F) ∧ (nElogicAND = nPConApp ⇔ F) ∧
  (nEliteral = nPConApp ⇔ F) ∧ (nElistop = nPConApp ⇔ F) ∧ (nElist2 = nPConApp ⇔ F) ∧ (nElist1 = nPConApp ⇔ F) ∧
  (nEhandle = nPConApp ⇔ F) ∧ (nEcomp = nPConApp ⇔ F) ∧ (nEbefore = nPConApp ⇔ F) ∧ (nEbase = nPConApp ⇔ F) ∧
  (nEapp = nPConApp ⇔ F) ∧ (nEadd = nPConApp ⇔ F) ∧ (nE = nPConApp ⇔ F) ∧ (nDtypeDecls = nPConApp ⇔ F) ∧
  (nDtypeDecl = nPConApp ⇔ F) ∧ (nDtypeCons = nPConApp ⇔ F) ∧ (nDecls = nPConApp ⇔ F) ∧ (nDecl = nPConApp ⇔ F) ∧
  (nDconstructor = nPConApp ⇔ F) ∧ (nDType = nPConApp ⇔ F) ∧ (nConstructorName = nPConApp ⇔ F) ∧
  (nCompOps = nPConApp ⇔ F) ∧ (nAndFDecls = nPConApp ⇔ F) ∧ (nAddOps = nPConApp ⇔ F) ∧
  (nOptionalSignatureAscription = nOptTypEqn ⇔ F) ∧ (nOptionalSignatureAscription = nOpID ⇔ F) ∧
  (nOptionalSignatureAscription = nNonETopLevelDecs ⇔ F) ∧ (nOptionalSignatureAscription = nMultOps ⇔ F) ∧
  (nOptionalSignatureAscription = nModPath ⇔ F) ∧ (nOptionalSignatureAscription = nListOps ⇔ F) ∧
  (nOptionalSignatureAscription = nLetDecs ⇔ F) ∧ (nOptionalSignatureAscription = nLetDec ⇔ F) ∧
  (nOptionalSignatureAscription = nFQV ⇔ F) ∧ (nOptionalSignatureAscription = nFDecl ⇔ F) ∧
  (nOptionalSignatureAscription = nEtyped ⇔ F) ∧ (nOptionalSignatureAscription = nEtuple ⇔ F) ∧
  (nOptionalSignatureAscription = nEseq ⇔ F) ∧ (nOptionalSignatureAscription = nErel ⇔ F) ∧
  (nOptionalSignatureAscription = nEmult ⇔ F) ∧ (nOptionalSignatureAscription = nElogicOR ⇔ F) ∧
  (nOptionalSignatureAscription = nElogicAND ⇔ F) ∧ (nOptionalSignatureAscription = nEliteral ⇔ F) ∧
  (nOptionalSignatureAscription = nElistop ⇔ F) ∧ (nOptionalSignatureAscription = nElist2 ⇔ F) ∧
  (nOptionalSignatureAscription = nElist1 ⇔ F) ∧ (nOptionalSignatureAscription = nEhandle ⇔ F) ∧
  (nOptionalSignatureAscription = nEcomp ⇔ F) ∧ (nOptionalSignatureAscription = nEbefore ⇔ F) ∧
  (nOptionalSignatureAscription = nEbase ⇔ F) ∧ (nOptionalSignatureAscription = nEapp ⇔ F) ∧
  (nOptionalSignatureAscription = nEadd ⇔ F) ∧ (nOptionalSignatureAscription = nE ⇔ F) ∧
  (nOptionalSignatureAscription = nDtypeDecls ⇔ F) ∧ (nOptionalSignatureAscription = nDtypeDecl ⇔ F) ∧
  (nOptionalSignatureAscription = nDtypeCons ⇔ F) ∧ (nOptionalSignatureAscription = nDecls ⇔ F) ∧
  (nOptionalSignatureAscription = nDecl ⇔ F) ∧ (nOptionalSignatureAscription = nDconstructor ⇔ F) ∧
  (nOptionalSignatureAscription = nDType ⇔ F) ∧ (nOptionalSignatureAscription = nConstructorName ⇔ F) ∧
  (nOptionalSignatureAscription = nCompOps ⇔ F) ∧ (nOptionalSignatureAscription = nAndFDecls ⇔ F) ∧
  (nOptionalSignatureAscription = nAddOps ⇔ F) ∧ (nOptTypEqn = nOptionalSignatureAscription ⇔ F) ∧
  (nOpID = nOptionalSignatureAscription ⇔ F) ∧ (nNonETopLevelDecs = nOptionalSignatureAscription ⇔ F) ∧
  (nMultOps = nOptionalSignatureAscription ⇔ F) ∧ (nModPath = nOptionalSignatureAscription ⇔ F) ∧
  (nListOps = nOptionalSignatureAscription ⇔ F) ∧ (nLetDecs = nOptionalSignatureAscription ⇔ F) ∧
  (nLetDec = nOptionalSignatureAscription ⇔ F) ∧ (nFQV = nOptionalSignatureAscription ⇔ F) ∧
  (nFDecl = nOptionalSignatureAscription ⇔ F) ∧ (nEtyped = nOptionalSignatureAscription ⇔ F) ∧
  (nEtuple = nOptionalSignatureAscription ⇔ F) ∧ (nEseq = nOptionalSignatureAscription ⇔ F) ∧
  (nErel = nOptionalSignatureAscription ⇔ F) ∧ (nEmult = nOptionalSignatureAscription ⇔ F) ∧
  (nElogicOR = nOptionalSignatureAscription ⇔ F) ∧ (nElogicAND = nOptionalSignatureAscription ⇔ F) ∧
  (nEliteral = nOptionalSignatureAscription ⇔ F) ∧ (nElistop = nOptionalSignatureAscription ⇔ F) ∧
  (nElist2 = nOptionalSignatureAscription ⇔ F) ∧ (nElist1 = nOptionalSignatureAscription ⇔ F) ∧
  (nEhandle = nOptionalSignatureAscription ⇔ F) ∧ (nEcomp = nOptionalSignatureAscription ⇔ F) ∧
  (nEbefore = nOptionalSignatureAscription ⇔ F) ∧ (nEbase = nOptionalSignatureAscription ⇔ F) ∧
  (nEapp = nOptionalSignatureAscription ⇔ F) ∧ (nEadd = nOptionalSignatureAscription ⇔ F) ∧
  (nE = nOptionalSignatureAscription ⇔ F) ∧ (nDtypeDecls = nOptionalSignatureAscription ⇔ F) ∧
  (nDtypeDecl = nOptionalSignatureAscription ⇔ F) ∧ (nDtypeCons = nOptionalSignatureAscription ⇔ F) ∧
  (nDecls = nOptionalSignatureAscription ⇔ F) ∧ (nDecl = nOptionalSignatureAscription ⇔ F) ∧
  (nDconstructor = nOptionalSignatureAscription ⇔ F) ∧ (nDType = nOptionalSignatureAscription ⇔ F) ∧
  (nConstructorName = nOptionalSignatureAscription ⇔ F) ∧ (nCompOps = nOptionalSignatureAscription ⇔ F) ∧
  (nAndFDecls = nOptionalSignatureAscription ⇔ F) ∧ (nAddOps = nOptionalSignatureAscription ⇔ F) ∧
  (nOptTypEqn = nOpID ⇔ F) ∧ (nOptTypEqn = nNonETopLevelDecs ⇔ F) ∧ (nOptTypEqn = nMultOps ⇔ F) ∧
  (nOptTypEqn = nModPath ⇔ F) ∧ (nOptTypEqn = nListOps ⇔ F) ∧ (nOptTypEqn = nLetDecs ⇔ F) ∧ (nOptTypEqn = nLetDec ⇔ F) ∧
  (nOptTypEqn = nFQV ⇔ F) ∧ (nOptTypEqn = nFDecl ⇔ F) ∧ (nOptTypEqn = nEtyped ⇔ F) ∧ (nOptTypEqn = nEtuple ⇔ F) ∧
  (nOptTypEqn = nEseq ⇔ F) ∧ (nOptTypEqn = nErel ⇔ F) ∧ (nOptTypEqn = nEmult ⇔ F) ∧ (nOptTypEqn = nElogicOR ⇔ F) ∧
  (nOptTypEqn = nElogicAND ⇔ F) ∧ (nOptTypEqn = nEliteral ⇔ F) ∧ (nOptTypEqn = nElistop ⇔ F) ∧
  (nOptTypEqn = nElist2 ⇔ F) ∧ (nOptTypEqn = nElist1 ⇔ F) ∧ (nOptTypEqn = nEhandle ⇔ F) ∧ (nOptTypEqn = nEcomp ⇔ F) ∧
  (nOptTypEqn = nEbefore ⇔ F) ∧ (nOptTypEqn = nEbase ⇔ F) ∧ (nOptTypEqn = nEapp ⇔ F) ∧ (nOptTypEqn = nEadd ⇔ F) ∧
  (nOptTypEqn = nE ⇔ F) ∧ (nOptTypEqn = nDtypeDecls ⇔ F) ∧ (nOptTypEqn = nDtypeDecl ⇔ F) ∧
  (nOptTypEqn = nDtypeCons ⇔ F) ∧ (nOptTypEqn = nDecls ⇔ F) ∧ (nOptTypEqn = nDecl ⇔ F) ∧
  (nOptTypEqn = nDconstructor ⇔ F) ∧ (nOptTypEqn = nDType ⇔ F) ∧ (nOptTypEqn = nConstructorName ⇔ F) ∧
  (nOptTypEqn = nCompOps ⇔ F) ∧ (nOptTypEqn = nAndFDecls ⇔ F) ∧ (nOptTypEqn = nAddOps ⇔ F) ∧ (nOpID = nOptTypEqn ⇔ F) ∧
  (nNonETopLevelDecs = nOptTypEqn ⇔ F) ∧ (nMultOps = nOptTypEqn ⇔ F) ∧ (nModPath = nOptTypEqn ⇔ F) ∧
  (nListOps = nOptTypEqn ⇔ F) ∧ (nLetDecs = nOptTypEqn ⇔ F) ∧ (nLetDec = nOptTypEqn ⇔ F) ∧ (nFQV = nOptTypEqn ⇔ F) ∧
  (nFDecl = nOptTypEqn ⇔ F) ∧ (nEtyped = nOptTypEqn ⇔ F) ∧ (nEtuple = nOptTypEqn ⇔ F) ∧ (nEseq = nOptTypEqn ⇔ F) ∧
  (nErel = nOptTypEqn ⇔ F) ∧ (nEmult = nOptTypEqn ⇔ F) ∧ (nElogicOR = nOptTypEqn ⇔ F) ∧ (nElogicAND = nOptTypEqn ⇔ F) ∧
  (nEliteral = nOptTypEqn ⇔ F) ∧ (nElistop = nOptTypEqn ⇔ F) ∧ (nElist2 = nOptTypEqn ⇔ F) ∧ (nElist1 = nOptTypEqn ⇔ F) ∧
  (nEhandle = nOptTypEqn ⇔ F) ∧ (nEcomp = nOptTypEqn ⇔ F) ∧ (nEbefore = nOptTypEqn ⇔ F) ∧ (nEbase = nOptTypEqn ⇔ F) ∧
  (nEapp = nOptTypEqn ⇔ F) ∧ (nEadd = nOptTypEqn ⇔ F) ∧ (nE = nOptTypEqn ⇔ F) ∧ (nDtypeDecls = nOptTypEqn ⇔ F) ∧
  (nDtypeDecl = nOptTypEqn ⇔ F) ∧ (nDtypeCons = nOptTypEqn ⇔ F) ∧ (nDecls = nOptTypEqn ⇔ F) ∧ (nDecl = nOptTypEqn ⇔ F) ∧
  (nDconstructor = nOptTypEqn ⇔ F) ∧ (nDType = nOptTypEqn ⇔ F) ∧ (nConstructorName = nOptTypEqn ⇔ F) ∧
  (nCompOps = nOptTypEqn ⇔ F) ∧ (nAndFDecls = nOptTypEqn ⇔ F) ∧ (nAddOps = nOptTypEqn ⇔ F) ∧
  (nOpID = nNonETopLevelDecs ⇔ F) ∧ (nOpID = nMultOps ⇔ F) ∧ (nOpID = nModPath ⇔ F) ∧ (nOpID = nListOps ⇔ F) ∧
  (nOpID = nLetDecs ⇔ F) ∧ (nOpID = nLetDec ⇔ F) ∧ (nOpID = nFQV ⇔ F) ∧ (nOpID = nFDecl ⇔ F) ∧ (nOpID = nEtyped ⇔ F) ∧
  (nOpID = nEtuple ⇔ F) ∧ (nOpID = nEseq ⇔ F) ∧ (nOpID = nErel ⇔ F) ∧ (nOpID = nEmult ⇔ F) ∧ (nOpID = nElogicOR ⇔ F) ∧
  (nOpID = nElogicAND ⇔ F) ∧ (nOpID = nEliteral ⇔ F) ∧ (nOpID = nElistop ⇔ F) ∧ (nOpID = nElist2 ⇔ F) ∧
  (nOpID = nElist1 ⇔ F) ∧ (nOpID = nEhandle ⇔ F) ∧ (nOpID = nEcomp ⇔ F) ∧ (nOpID = nEbefore ⇔ F) ∧
  (nOpID = nEbase ⇔ F) ∧ (nOpID = nEapp ⇔ F) ∧ (nOpID = nEadd ⇔ F) ∧ (nOpID = nE ⇔ F) ∧ (nOpID = nDtypeDecls ⇔ F) ∧
  (nOpID = nDtypeDecl ⇔ F) ∧ (nOpID = nDtypeCons ⇔ F) ∧ (nOpID = nDecls ⇔ F) ∧ (nOpID = nDecl ⇔ F) ∧
  (nOpID = nDconstructor ⇔ F) ∧ (nOpID = nDType ⇔ F) ∧ (nOpID = nConstructorName ⇔ F) ∧ (nOpID = nCompOps ⇔ F) ∧
  (nOpID = nAndFDecls ⇔ F) ∧ (nOpID = nAddOps ⇔ F) ∧ (nNonETopLevelDecs = nOpID ⇔ F) ∧ (nMultOps = nOpID ⇔ F) ∧
  (nModPath = nOpID ⇔ F) ∧ (nListOps = nOpID ⇔ F) ∧ (nLetDecs = nOpID ⇔ F) ∧ (nLetDec = nOpID ⇔ F) ∧
  (nFQV = nOpID ⇔ F) ∧ (nFDecl = nOpID ⇔ F) ∧ (nEtyped = nOpID ⇔ F) ∧ (nEtuple = nOpID ⇔ F) ∧ (nEseq = nOpID ⇔ F) ∧
  (nErel = nOpID ⇔ F) ∧ (nEmult = nOpID ⇔ F) ∧ (nElogicOR = nOpID ⇔ F) ∧ (nElogicAND = nOpID ⇔ F) ∧
  (nEliteral = nOpID ⇔ F) ∧ (nElistop = nOpID ⇔ F) ∧ (nElist2 = nOpID ⇔ F) ∧ (nElist1 = nOpID ⇔ F) ∧
  (nEhandle = nOpID ⇔ F) ∧ (nEcomp = nOpID ⇔ F) ∧ (nEbefore = nOpID ⇔ F) ∧ (nEbase = nOpID ⇔ F) ∧ (nEapp = nOpID ⇔ F) ∧
  (nEadd = nOpID ⇔ F) ∧ (nE = nOpID ⇔ F) ∧ (nDtypeDecls = nOpID ⇔ F) ∧ (nDtypeDecl = nOpID ⇔ F) ∧
  (nDtypeCons = nOpID ⇔ F) ∧ (nDecls = nOpID ⇔ F) ∧ (nDecl = nOpID ⇔ F) ∧ (nDconstructor = nOpID ⇔ F) ∧
  (nDType = nOpID ⇔ F) ∧ (nConstructorName = nOpID ⇔ F) ∧ (nCompOps = nOpID ⇔ F) ∧ (nAndFDecls = nOpID ⇔ F) ∧
  (nAddOps = nOpID ⇔ F) ∧ (nNonETopLevelDecs = nMultOps ⇔ F) ∧ (nNonETopLevelDecs = nModPath ⇔ F) ∧
  (nNonETopLevelDecs = nListOps ⇔ F) ∧ (nNonETopLevelDecs = nLetDecs ⇔ F) ∧ (nNonETopLevelDecs = nLetDec ⇔ F) ∧
  (nNonETopLevelDecs = nFQV ⇔ F) ∧ (nNonETopLevelDecs = nFDecl ⇔ F) ∧ (nNonETopLevelDecs = nEtyped ⇔ F) ∧
  (nNonETopLevelDecs = nEtuple ⇔ F) ∧ (nNonETopLevelDecs = nEseq ⇔ F) ∧ (nNonETopLevelDecs = nErel ⇔ F) ∧
  (nNonETopLevelDecs = nEmult ⇔ F) ∧ (nNonETopLevelDecs = nElogicOR ⇔ F) ∧ (nNonETopLevelDecs = nElogicAND ⇔ F) ∧
  (nNonETopLevelDecs = nEliteral ⇔ F) ∧ (nNonETopLevelDecs = nElistop ⇔ F) ∧ (nNonETopLevelDecs = nElist2 ⇔ F) ∧
  (nNonETopLevelDecs = nElist1 ⇔ F) ∧ (nNonETopLevelDecs = nEhandle ⇔ F) ∧ (nNonETopLevelDecs = nEcomp ⇔ F) ∧
  (nNonETopLevelDecs = nEbefore ⇔ F) ∧ (nNonETopLevelDecs = nEbase ⇔ F) ∧ (nNonETopLevelDecs = nEapp ⇔ F) ∧
  (nNonETopLevelDecs = nEadd ⇔ F) ∧ (nNonETopLevelDecs = nE ⇔ F) ∧ (nNonETopLevelDecs = nDtypeDecls ⇔ F) ∧
  (nNonETopLevelDecs = nDtypeDecl ⇔ F) ∧ (nNonETopLevelDecs = nDtypeCons ⇔ F) ∧ (nNonETopLevelDecs = nDecls ⇔ F) ∧
  (nNonETopLevelDecs = nDecl ⇔ F) ∧ (nNonETopLevelDecs = nDconstructor ⇔ F) ∧ (nNonETopLevelDecs = nDType ⇔ F) ∧
  (nNonETopLevelDecs = nConstructorName ⇔ F) ∧ (nNonETopLevelDecs = nCompOps ⇔ F) ∧
  (nNonETopLevelDecs = nAndFDecls ⇔ F) ∧ (nNonETopLevelDecs = nAddOps ⇔ F) ∧ (nMultOps = nNonETopLevelDecs ⇔ F) ∧
  (nModPath = nNonETopLevelDecs ⇔ F) ∧ (nListOps = nNonETopLevelDecs ⇔ F) ∧ (nLetDecs = nNonETopLevelDecs ⇔ F) ∧
  (nLetDec = nNonETopLevelDecs ⇔ F) ∧ (nFQV = nNonETopLevelDecs ⇔ F) ∧ (nFDecl = nNonETopLevelDecs ⇔ F) ∧
  (nEtyped = nNonETopLevelDecs ⇔ F) ∧ (nEtuple = nNonETopLevelDecs ⇔ F) ∧ (nEseq = nNonETopLevelDecs ⇔ F) ∧
  (nErel = nNonETopLevelDecs ⇔ F) ∧ (nEmult = nNonETopLevelDecs ⇔ F) ∧ (nElogicOR = nNonETopLevelDecs ⇔ F) ∧
  (nElogicAND = nNonETopLevelDecs ⇔ F) ∧ (nEliteral = nNonETopLevelDecs ⇔ F) ∧ (nElistop = nNonETopLevelDecs ⇔ F) ∧
  (nElist2 = nNonETopLevelDecs ⇔ F) ∧ (nElist1 = nNonETopLevelDecs ⇔ F) ∧ (nEhandle = nNonETopLevelDecs ⇔ F) ∧
  (nEcomp = nNonETopLevelDecs ⇔ F) ∧ (nEbefore = nNonETopLevelDecs ⇔ F) ∧ (nEbase = nNonETopLevelDecs ⇔ F) ∧
  (nEapp = nNonETopLevelDecs ⇔ F) ∧ (nEadd = nNonETopLevelDecs ⇔ F) ∧ (nE = nNonETopLevelDecs ⇔ F) ∧
  (nDtypeDecls = nNonETopLevelDecs ⇔ F) ∧ (nDtypeDecl = nNonETopLevelDecs ⇔ F) ∧ (nDtypeCons = nNonETopLevelDecs ⇔ F) ∧
  (nDecls = nNonETopLevelDecs ⇔ F) ∧ (nDecl = nNonETopLevelDecs ⇔ F) ∧ (nDconstructor = nNonETopLevelDecs ⇔ F) ∧
  (nDType = nNonETopLevelDecs ⇔ F) ∧ (nConstructorName = nNonETopLevelDecs ⇔ F) ∧ (nCompOps = nNonETopLevelDecs ⇔ F) ∧
  (nAndFDecls = nNonETopLevelDecs ⇔ F) ∧ (nAddOps = nNonETopLevelDecs ⇔ F) ∧ (nMultOps = nModPath ⇔ F) ∧
  (nMultOps = nListOps ⇔ F) ∧ (nMultOps = nLetDecs ⇔ F) ∧ (nMultOps = nLetDec ⇔ F) ∧ (nMultOps = nFQV ⇔ F) ∧
  (nMultOps = nFDecl ⇔ F) ∧ (nMultOps = nEtyped ⇔ F) ∧ (nMultOps = nEtuple ⇔ F) ∧ (nMultOps = nEseq ⇔ F) ∧
  (nMultOps = nErel ⇔ F) ∧ (nMultOps = nEmult ⇔ F) ∧ (nMultOps = nElogicOR ⇔ F) ∧ (nMultOps = nElogicAND ⇔ F) ∧
  (nMultOps = nEliteral ⇔ F) ∧ (nMultOps = nElistop ⇔ F) ∧ (nMultOps = nElist2 ⇔ F) ∧ (nMultOps = nElist1 ⇔ F) ∧
  (nMultOps = nEhandle ⇔ F) ∧ (nMultOps = nEcomp ⇔ F) ∧ (nMultOps = nEbefore ⇔ F) ∧ (nMultOps = nEbase ⇔ F) ∧
  (nMultOps = nEapp ⇔ F) ∧ (nMultOps = nEadd ⇔ F) ∧ (nMultOps = nE ⇔ F) ∧ (nMultOps = nDtypeDecls ⇔ F) ∧
  (nMultOps = nDtypeDecl ⇔ F) ∧ (nMultOps = nDtypeCons ⇔ F) ∧ (nMultOps = nDecls ⇔ F) ∧ (nMultOps = nDecl ⇔ F) ∧
  (nMultOps = nDconstructor ⇔ F) ∧ (nMultOps = nDType ⇔ F) ∧ (nMultOps = nConstructorName ⇔ F) ∧
  (nMultOps = nCompOps ⇔ F) ∧ (nMultOps = nAndFDecls ⇔ F) ∧ (nMultOps = nAddOps ⇔ F) ∧ (nModPath = nMultOps ⇔ F) ∧
  (nListOps = nMultOps ⇔ F) ∧ (nLetDecs = nMultOps ⇔ F) ∧ (nLetDec = nMultOps ⇔ F) ∧ (nFQV = nMultOps ⇔ F) ∧
  (nFDecl = nMultOps ⇔ F) ∧ (nEtyped = nMultOps ⇔ F) ∧ (nEtuple = nMultOps ⇔ F) ∧ (nEseq = nMultOps ⇔ F) ∧
  (nErel = nMultOps ⇔ F) ∧ (nEmult = nMultOps ⇔ F) ∧ (nElogicOR = nMultOps ⇔ F) ∧ (nElogicAND = nMultOps ⇔ F) ∧
  (nEliteral = nMultOps ⇔ F) ∧ (nElistop = nMultOps ⇔ F) ∧ (nElist2 = nMultOps ⇔ F) ∧ (nElist1 = nMultOps ⇔ F) ∧
  (nEhandle = nMultOps ⇔ F) ∧ (nEcomp = nMultOps ⇔ F) ∧ (nEbefore = nMultOps ⇔ F) ∧ (nEbase = nMultOps ⇔ F) ∧
  (nEapp = nMultOps ⇔ F) ∧ (nEadd = nMultOps ⇔ F) ∧ (nE = nMultOps ⇔ F) ∧ (nDtypeDecls = nMultOps ⇔ F) ∧
  (nDtypeDecl = nMultOps ⇔ F) ∧ (nDtypeCons = nMultOps ⇔ F) ∧ (nDecls = nMultOps ⇔ F) ∧ (nDecl = nMultOps ⇔ F) ∧
  (nDconstructor = nMultOps ⇔ F) ∧ (nDType = nMultOps ⇔ F) ∧ (nConstructorName = nMultOps ⇔ F) ∧
  (nCompOps = nMultOps ⇔ F) ∧ (nAndFDecls = nMultOps ⇔ F) ∧ (nAddOps = nMultOps ⇔ F) ∧ (nModPath = nListOps ⇔ F) ∧
  (nModPath = nLetDecs ⇔ F) ∧ (nModPath = nLetDec ⇔ F) ∧ (nModPath = nFQV ⇔ F) ∧ (nModPath = nFDecl ⇔ F) ∧
  (nModPath = nEtyped ⇔ F) ∧ (nModPath = nEtuple ⇔ F) ∧ (nModPath = nEseq ⇔ F) ∧ (nModPath = nErel ⇔ F) ∧
  (nModPath = nEmult ⇔ F) ∧ (nModPath = nElogicOR ⇔ F) ∧ (nModPath = nElogicAND ⇔ F) ∧ (nModPath = nEliteral ⇔ F) ∧
  (nModPath = nElistop ⇔ F) ∧ (nModPath = nElist2 ⇔ F) ∧ (nModPath = nElist1 ⇔ F) ∧ (nModPath = nEhandle ⇔ F) ∧
  (nModPath = nEcomp ⇔ F) ∧ (nModPath = nEbefore ⇔ F) ∧ (nModPath = nEbase ⇔ F) ∧ (nModPath = nEapp ⇔ F) ∧
  (nModPath = nEadd ⇔ F) ∧ (nModPath = nE ⇔ F) ∧ (nModPath = nDtypeDecls ⇔ F) ∧ (nModPath = nDtypeDecl ⇔ F) ∧
  (nModPath = nDtypeCons ⇔ F) ∧ (nModPath = nDecls ⇔ F) ∧ (nModPath = nDecl ⇔ F) ∧ (nModPath = nDconstructor ⇔ F) ∧
  (nModPath = nDType ⇔ F) ∧ (nModPath = nConstructorName ⇔ F) ∧ (nModPath = nCompOps ⇔ F) ∧
  (nModPath = nAndFDecls ⇔ F) ∧ (nModPath = nAddOps ⇔ F) ∧ (nListOps = nModPath ⇔ F) ∧ (nLetDecs = nModPath ⇔ F) ∧
  (nLetDec = nModPath ⇔ F) ∧ (nFQV = nModPath ⇔ F) ∧ (nFDecl = nModPath ⇔ F) ∧ (nEtyped = nModPath ⇔ F) ∧
  (nEtuple = nModPath ⇔ F) ∧ (nEseq = nModPath ⇔ F) ∧ (nErel = nModPath ⇔ F) ∧ (nEmult = nModPath ⇔ F) ∧
  (nElogicOR = nModPath ⇔ F) ∧ (nElogicAND = nModPath ⇔ F) ∧ (nEliteral = nModPath ⇔ F) ∧ (nElistop = nModPath ⇔ F) ∧
  (nElist2 = nModPath ⇔ F) ∧ (nElist1 = nModPath ⇔ F) ∧ (nEhandle = nModPath ⇔ F) ∧ (nEcomp = nModPath ⇔ F) ∧
  (nEbefore = nModPath ⇔ F) ∧ (nEbase = nModPath ⇔ F) ∧ (nEapp = nModPath ⇔ F) ∧ (nEadd = nModPath ⇔ F) ∧
  (nE = nModPath ⇔ F) ∧ (nDtypeDecls = nModPath ⇔ F) ∧ (nDtypeDecl = nModPath ⇔ F) ∧ (nDtypeCons = nModPath ⇔ F) ∧
  (nDecls = nModPath ⇔ F) ∧ (nDecl = nModPath ⇔ F) ∧ (nDconstructor = nModPath ⇔ F) ∧ (nDType = nModPath ⇔ F) ∧
  (nConstructorName = nModPath ⇔ F) ∧ (nCompOps = nModPath ⇔ F) ∧ (nAndFDecls = nModPath ⇔ F) ∧
  (nAddOps = nModPath ⇔ F) ∧ (nListOps = nLetDecs ⇔ F) ∧ (nListOps = nLetDec ⇔ F) ∧ (nListOps = nFQV ⇔ F) ∧
  (nListOps = nFDecl ⇔ F) ∧ (nListOps = nEtyped ⇔ F) ∧ (nListOps = nEtuple ⇔ F) ∧ (nListOps = nEseq ⇔ F) ∧
  (nListOps = nErel ⇔ F) ∧ (nListOps = nEmult ⇔ F) ∧ (nListOps = nElogicOR ⇔ F) ∧ (nListOps = nElogicAND ⇔ F) ∧
  (nListOps = nEliteral ⇔ F) ∧ (nListOps = nElistop ⇔ F) ∧ (nListOps = nElist2 ⇔ F) ∧ (nListOps = nElist1 ⇔ F) ∧
  (nListOps = nEhandle ⇔ F) ∧ (nListOps = nEcomp ⇔ F) ∧ (nListOps = nEbefore ⇔ F) ∧ (nListOps = nEbase ⇔ F) ∧
  (nListOps = nEapp ⇔ F) ∧ (nListOps = nEadd ⇔ F) ∧ (nListOps = nE ⇔ F) ∧ (nListOps = nDtypeDecls ⇔ F) ∧
  (nListOps = nDtypeDecl ⇔ F) ∧ (nListOps = nDtypeCons ⇔ F) ∧ (nListOps = nDecls ⇔ F) ∧ (nListOps = nDecl ⇔ F) ∧
  (nListOps = nDconstructor ⇔ F) ∧ (nListOps = nDType ⇔ F) ∧ (nListOps = nConstructorName ⇔ F) ∧
  (nListOps = nCompOps ⇔ F) ∧ (nListOps = nAndFDecls ⇔ F) ∧ (nListOps = nAddOps ⇔ F) ∧ (nLetDecs = nListOps ⇔ F) ∧
  (nLetDec = nListOps ⇔ F) ∧ (nFQV = nListOps ⇔ F) ∧ (nFDecl = nListOps ⇔ F) ∧ (nEtyped = nListOps ⇔ F) ∧
  (nEtuple = nListOps ⇔ F) ∧ (nEseq = nListOps ⇔ F) ∧ (nErel = nListOps ⇔ F) ∧ (nEmult = nListOps ⇔ F) ∧
  (nElogicOR = nListOps ⇔ F) ∧ (nElogicAND = nListOps ⇔ F) ∧ (nEliteral = nListOps ⇔ F) ∧ (nElistop = nListOps ⇔ F) ∧
  (nElist2 = nListOps ⇔ F) ∧ (nElist1 = nListOps ⇔ F) ∧ (nEhandle = nListOps ⇔ F) ∧ (nEcomp = nListOps ⇔ F) ∧
  (nEbefore = nListOps ⇔ F) ∧ (nEbase = nListOps ⇔ F) ∧ (nEapp = nListOps ⇔ F) ∧ (nEadd = nListOps ⇔ F) ∧
  (nE = nListOps ⇔ F) ∧ (nDtypeDecls = nListOps ⇔ F) ∧ (nDtypeDecl = nListOps ⇔ F) ∧ (nDtypeCons = nListOps ⇔ F) ∧
  (nDecls = nListOps ⇔ F) ∧ (nDecl = nListOps ⇔ F) ∧ (nDconstructor = nListOps ⇔ F) ∧ (nDType = nListOps ⇔ F) ∧
  (nConstructorName = nListOps ⇔ F) ∧ (nCompOps = nListOps ⇔ F) ∧ (nAndFDecls = nListOps ⇔ F) ∧
  (nAddOps = nListOps ⇔ F) ∧ (nLetDecs = nLetDec ⇔ F) ∧ (nLetDecs = nFQV ⇔ F) ∧ (nLetDecs = nFDecl ⇔ F) ∧
  (nLetDecs = nEtyped ⇔ F) ∧ (nLetDecs = nEtuple ⇔ F) ∧ (nLetDecs = nEseq ⇔ F) ∧ (nLetDecs = nErel ⇔ F) ∧
  (nLetDecs = nEmult ⇔ F) ∧ (nLetDecs = nElogicOR ⇔ F) ∧ (nLetDecs = nElogicAND ⇔ F) ∧ (nLetDecs = nEliteral ⇔ F) ∧
  (nLetDecs = nElistop ⇔ F) ∧ (nLetDecs = nElist2 ⇔ F) ∧ (nLetDecs = nElist1 ⇔ F) ∧ (nLetDecs = nEhandle ⇔ F) ∧
  (nLetDecs = nEcomp ⇔ F) ∧ (nLetDecs = nEbefore ⇔ F) ∧ (nLetDecs = nEbase ⇔ F) ∧ (nLetDecs = nEapp ⇔ F) ∧
  (nLetDecs = nEadd ⇔ F) ∧ (nLetDecs = nE ⇔ F) ∧ (nLetDecs = nDtypeDecls ⇔ F) ∧ (nLetDecs = nDtypeDecl ⇔ F) ∧
  (nLetDecs = nDtypeCons ⇔ F) ∧ (nLetDecs = nDecls ⇔ F) ∧ (nLetDecs = nDecl ⇔ F) ∧ (nLetDecs = nDconstructor ⇔ F) ∧
  (nLetDecs = nDType ⇔ F) ∧ (nLetDecs = nConstructorName ⇔ F) ∧ (nLetDecs = nCompOps ⇔ F) ∧
  (nLetDecs = nAndFDecls ⇔ F) ∧ (nLetDecs = nAddOps ⇔ F) ∧ (nLetDec = nLetDecs ⇔ F) ∧ (nFQV = nLetDecs ⇔ F) ∧
  (nFDecl = nLetDecs ⇔ F) ∧ (nEtyped = nLetDecs ⇔ F) ∧ (nEtuple = nLetDecs ⇔ F) ∧ (nEseq = nLetDecs ⇔ F) ∧
  (nErel = nLetDecs ⇔ F) ∧ (nEmult = nLetDecs ⇔ F) ∧ (nElogicOR = nLetDecs ⇔ F) ∧ (nElogicAND = nLetDecs ⇔ F) ∧
  (nEliteral = nLetDecs ⇔ F) ∧ (nElistop = nLetDecs ⇔ F) ∧ (nElist2 = nLetDecs ⇔ F) ∧ (nElist1 = nLetDecs ⇔ F) ∧
  (nEhandle = nLetDecs ⇔ F) ∧ (nEcomp = nLetDecs ⇔ F) ∧ (nEbefore = nLetDecs ⇔ F) ∧ (nEbase = nLetDecs ⇔ F) ∧
  (nEapp = nLetDecs ⇔ F) ∧ (nEadd = nLetDecs ⇔ F) ∧ (nE = nLetDecs ⇔ F) ∧ (nDtypeDecls = nLetDecs ⇔ F) ∧
  (nDtypeDecl = nLetDecs ⇔ F) ∧ (nDtypeCons = nLetDecs ⇔ F) ∧ (nDecls = nLetDecs ⇔ F) ∧ (nDecl = nLetDecs ⇔ F) ∧
  (nDconstructor = nLetDecs ⇔ F) ∧ (nDType = nLetDecs ⇔ F) ∧ (nConstructorName = nLetDecs ⇔ F) ∧
  (nCompOps = nLetDecs ⇔ F) ∧ (nAndFDecls = nLetDecs ⇔ F) ∧ (nAddOps = nLetDecs ⇔ F) ∧ (nLetDec = nFQV ⇔ F) ∧
  (nLetDec = nFDecl ⇔ F) ∧ (nLetDec = nEtyped ⇔ F) ∧ (nLetDec = nEtuple ⇔ F) ∧ (nLetDec = nEseq ⇔ F) ∧
  (nLetDec = nErel ⇔ F) ∧ (nLetDec = nEmult ⇔ F) ∧ (nLetDec = nElogicOR ⇔ F) ∧ (nLetDec = nElogicAND ⇔ F) ∧
  (nLetDec = nEliteral ⇔ F) ∧ (nLetDec = nElistop ⇔ F) ∧ (nLetDec = nElist2 ⇔ F) ∧ (nLetDec = nElist1 ⇔ F) ∧
  (nLetDec = nEhandle ⇔ F) ∧ (nLetDec = nEcomp ⇔ F) ∧ (nLetDec = nEbefore ⇔ F) ∧ (nLetDec = nEbase ⇔ F) ∧
  (nLetDec = nEapp ⇔ F) ∧ (nLetDec = nEadd ⇔ F) ∧ (nLetDec = nE ⇔ F) ∧ (nLetDec = nDtypeDecls ⇔ F) ∧
  (nLetDec = nDtypeDecl ⇔ F) ∧ (nLetDec = nDtypeCons ⇔ F) ∧ (nLetDec = nDecls ⇔ F) ∧ (nLetDec = nDecl ⇔ F) ∧
  (nLetDec = nDconstructor ⇔ F) ∧ (nLetDec = nDType ⇔ F) ∧ (nLetDec = nConstructorName ⇔ F) ∧ (nLetDec = nCompOps ⇔ F) ∧
  (nLetDec = nAndFDecls ⇔ F) ∧ (nLetDec = nAddOps ⇔ F) ∧ (nFQV = nLetDec ⇔ F) ∧ (nFDecl = nLetDec ⇔ F) ∧
  (nEtyped = nLetDec ⇔ F) ∧ (nEtuple = nLetDec ⇔ F) ∧ (nEseq = nLetDec ⇔ F) ∧ (nErel = nLetDec ⇔ F) ∧
  (nEmult = nLetDec ⇔ F) ∧ (nElogicOR = nLetDec ⇔ F) ∧ (nElogicAND = nLetDec ⇔ F) ∧ (nEliteral = nLetDec ⇔ F) ∧
  (nElistop = nLetDec ⇔ F) ∧ (nElist2 = nLetDec ⇔ F) ∧ (nElist1 = nLetDec ⇔ F) ∧ (nEhandle = nLetDec ⇔ F) ∧
  (nEcomp = nLetDec ⇔ F) ∧ (nEbefore = nLetDec ⇔ F) ∧ (nEbase = nLetDec ⇔ F) ∧ (nEapp = nLetDec ⇔ F) ∧
  (nEadd = nLetDec ⇔ F) ∧ (nE = nLetDec ⇔ F) ∧ (nDtypeDecls = nLetDec ⇔ F) ∧ (nDtypeDecl = nLetDec ⇔ F) ∧
  (nDtypeCons = nLetDec ⇔ F) ∧ (nDecls = nLetDec ⇔ F) ∧ (nDecl = nLetDec ⇔ F) ∧ (nDconstructor = nLetDec ⇔ F) ∧
  (nDType = nLetDec ⇔ F) ∧ (nConstructorName = nLetDec ⇔ F) ∧ (nCompOps = nLetDec ⇔ F) ∧ (nAndFDecls = nLetDec ⇔ F) ∧
  (nAddOps = nLetDec ⇔ F) ∧ (nFQV = nFDecl ⇔ F) ∧ (nFQV = nEtyped ⇔ F) ∧ (nFQV = nEtuple ⇔ F) ∧ (nFQV = nEseq ⇔ F) ∧
  (nFQV = nErel ⇔ F) ∧ (nFQV = nEmult ⇔ F) ∧ (nFQV = nElogicOR ⇔ F) ∧ (nFQV = nElogicAND ⇔ F) ∧ (nFQV = nEliteral ⇔ F) ∧
  (nFQV = nElistop ⇔ F) ∧ (nFQV = nElist2 ⇔ F) ∧ (nFQV = nElist1 ⇔ F) ∧ (nFQV = nEhandle ⇔ F) ∧ (nFQV = nEcomp ⇔ F) ∧
  (nFQV = nEbefore ⇔ F) ∧ (nFQV = nEbase ⇔ F) ∧ (nFQV = nEapp ⇔ F) ∧ (nFQV = nEadd ⇔ F) ∧ (nFQV = nE ⇔ F) ∧
  (nFQV = nDtypeDecls ⇔ F) ∧ (nFQV = nDtypeDecl ⇔ F) ∧ (nFQV = nDtypeCons ⇔ F) ∧ (nFQV = nDecls ⇔ F) ∧
  (nFQV = nDecl ⇔ F) ∧ (nFQV = nDconstructor ⇔ F) ∧ (nFQV = nDType ⇔ F) ∧ (nFQV = nConstructorName ⇔ F) ∧
  (nFQV = nCompOps ⇔ F) ∧ (nFQV = nAndFDecls ⇔ F) ∧ (nFQV = nAddOps ⇔ F) ∧ (nFDecl = nFQV ⇔ F) ∧ (nEtyped = nFQV ⇔ F) ∧
  (nEtuple = nFQV ⇔ F) ∧ (nEseq = nFQV ⇔ F) ∧ (nErel = nFQV ⇔ F) ∧ (nEmult = nFQV ⇔ F) ∧ (nElogicOR = nFQV ⇔ F) ∧
  (nElogicAND = nFQV ⇔ F) ∧ (nEliteral = nFQV ⇔ F) ∧ (nElistop = nFQV ⇔ F) ∧ (nElist2 = nFQV ⇔ F) ∧
  (nElist1 = nFQV ⇔ F) ∧ (nEhandle = nFQV ⇔ F) ∧ (nEcomp = nFQV ⇔ F) ∧ (nEbefore = nFQV ⇔ F) ∧ (nEbase = nFQV ⇔ F) ∧
  (nEapp = nFQV ⇔ F) ∧ (nEadd = nFQV ⇔ F) ∧ (nE = nFQV ⇔ F) ∧ (nDtypeDecls = nFQV ⇔ F) ∧ (nDtypeDecl = nFQV ⇔ F) ∧
  (nDtypeCons = nFQV ⇔ F) ∧ (nDecls = nFQV ⇔ F) ∧ (nDecl = nFQV ⇔ F) ∧ (nDconstructor = nFQV ⇔ F) ∧
  (nDType = nFQV ⇔ F) ∧ (nConstructorName = nFQV ⇔ F) ∧ (nCompOps = nFQV ⇔ F) ∧ (nAndFDecls = nFQV ⇔ F) ∧
  (nAddOps = nFQV ⇔ F) ∧ (nFDecl = nEtyped ⇔ F) ∧ (nFDecl = nEtuple ⇔ F) ∧ (nFDecl = nEseq ⇔ F) ∧ (nFDecl = nErel ⇔ F) ∧
  (nFDecl = nEmult ⇔ F) ∧ (nFDecl = nElogicOR ⇔ F) ∧ (nFDecl = nElogicAND ⇔ F) ∧ (nFDecl = nEliteral ⇔ F) ∧
  (nFDecl = nElistop ⇔ F) ∧ (nFDecl = nElist2 ⇔ F) ∧ (nFDecl = nElist1 ⇔ F) ∧ (nFDecl = nEhandle ⇔ F) ∧
  (nFDecl = nEcomp ⇔ F) ∧ (nFDecl = nEbefore ⇔ F) ∧ (nFDecl = nEbase ⇔ F) ∧ (nFDecl = nEapp ⇔ F) ∧
  (nFDecl = nEadd ⇔ F) ∧ (nFDecl = nE ⇔ F) ∧ (nFDecl = nDtypeDecls ⇔ F) ∧ (nFDecl = nDtypeDecl ⇔ F) ∧
  (nFDecl = nDtypeCons ⇔ F) ∧ (nFDecl = nDecls ⇔ F) ∧ (nFDecl = nDecl ⇔ F) ∧ (nFDecl = nDconstructor ⇔ F) ∧
  (nFDecl = nDType ⇔ F) ∧ (nFDecl = nConstructorName ⇔ F) ∧ (nFDecl = nCompOps ⇔ F) ∧ (nFDecl = nAndFDecls ⇔ F) ∧
  (nFDecl = nAddOps ⇔ F) ∧ (nEtyped = nFDecl ⇔ F) ∧ (nEtuple = nFDecl ⇔ F) ∧ (nEseq = nFDecl ⇔ F) ∧
  (nErel = nFDecl ⇔ F) ∧ (nEmult = nFDecl ⇔ F) ∧ (nElogicOR = nFDecl ⇔ F) ∧ (nElogicAND = nFDecl ⇔ F) ∧
  (nEliteral = nFDecl ⇔ F) ∧ (nElistop = nFDecl ⇔ F) ∧ (nElist2 = nFDecl ⇔ F) ∧ (nElist1 = nFDecl ⇔ F) ∧
  (nEhandle = nFDecl ⇔ F) ∧ (nEcomp = nFDecl ⇔ F) ∧ (nEbefore = nFDecl ⇔ F) ∧ (nEbase = nFDecl ⇔ F) ∧
  (nEapp = nFDecl ⇔ F) ∧ (nEadd = nFDecl ⇔ F) ∧ (nE = nFDecl ⇔ F) ∧ (nDtypeDecls = nFDecl ⇔ F) ∧
  (nDtypeDecl = nFDecl ⇔ F) ∧ (nDtypeCons = nFDecl ⇔ F) ∧ (nDecls = nFDecl ⇔ F) ∧ (nDecl = nFDecl ⇔ F) ∧
  (nDconstructor = nFDecl ⇔ F) ∧ (nDType = nFDecl ⇔ F) ∧ (nConstructorName = nFDecl ⇔ F) ∧ (nCompOps = nFDecl ⇔ F) ∧
  (nAndFDecls = nFDecl ⇔ F) ∧ (nAddOps = nFDecl ⇔ F) ∧ (nEtyped = nEtuple ⇔ F) ∧ (nEtyped = nEseq ⇔ F) ∧
  (nEtyped = nErel ⇔ F) ∧ (nEtyped = nEmult ⇔ F) ∧ (nEtyped = nElogicOR ⇔ F) ∧ (nEtyped = nElogicAND ⇔ F) ∧
  (nEtyped = nEliteral ⇔ F) ∧ (nEtyped = nElistop ⇔ F) ∧ (nEtyped = nElist2 ⇔ F) ∧ (nEtyped = nElist1 ⇔ F) ∧
  (nEtyped = nEhandle ⇔ F) ∧ (nEtyped = nEcomp ⇔ F) ∧ (nEtyped = nEbefore ⇔ F) ∧ (nEtyped = nEbase ⇔ F) ∧
  (nEtyped = nEapp ⇔ F) ∧ (nEtyped = nEadd ⇔ F) ∧ (nEtyped = nE ⇔ F) ∧ (nEtyped = nDtypeDecls ⇔ F) ∧
  (nEtyped = nDtypeDecl ⇔ F) ∧ (nEtyped = nDtypeCons ⇔ F) ∧ (nEtyped = nDecls ⇔ F) ∧ (nEtyped = nDecl ⇔ F) ∧
  (nEtyped = nDconstructor ⇔ F) ∧ (nEtyped = nDType ⇔ F) ∧ (nEtyped = nConstructorName ⇔ F) ∧ (nEtyped = nCompOps ⇔ F) ∧
  (nEtyped = nAndFDecls ⇔ F) ∧ (nEtyped = nAddOps ⇔ F) ∧ (nEtuple = nEtyped ⇔ F) ∧ (nEseq = nEtyped ⇔ F) ∧
  (nErel = nEtyped ⇔ F) ∧ (nEmult = nEtyped ⇔ F) ∧ (nElogicOR = nEtyped ⇔ F) ∧ (nElogicAND = nEtyped ⇔ F) ∧
  (nEliteral = nEtyped ⇔ F) ∧ (nElistop = nEtyped ⇔ F) ∧ (nElist2 = nEtyped ⇔ F) ∧ (nElist1 = nEtyped ⇔ F) ∧
  (nEhandle = nEtyped ⇔ F) ∧ (nEcomp = nEtyped ⇔ F) ∧ (nEbefore = nEtyped ⇔ F) ∧ (nEbase = nEtyped ⇔ F) ∧
  (nEapp = nEtyped ⇔ F) ∧ (nEadd = nEtyped ⇔ F) ∧ (nE = nEtyped ⇔ F) ∧ (nDtypeDecls = nEtyped ⇔ F) ∧
  (nDtypeDecl = nEtyped ⇔ F) ∧ (nDtypeCons = nEtyped ⇔ F) ∧ (nDecls = nEtyped ⇔ F) ∧ (nDecl = nEtyped ⇔ F) ∧
  (nDconstructor = nEtyped ⇔ F) ∧ (nDType = nEtyped ⇔ F) ∧ (nConstructorName = nEtyped ⇔ F) ∧ (nCompOps = nEtyped ⇔ F) ∧
  (nAndFDecls = nEtyped ⇔ F) ∧ (nAddOps = nEtyped ⇔ F) ∧ (nEtuple = nEseq ⇔ F) ∧ (nEtuple = nErel ⇔ F) ∧
  (nEtuple = nEmult ⇔ F) ∧ (nEtuple = nElogicOR ⇔ F) ∧ (nEtuple = nElogicAND ⇔ F) ∧ (nEtuple = nEliteral ⇔ F) ∧
  (nEtuple = nElistop ⇔ F) ∧ (nEtuple = nElist2 ⇔ F) ∧ (nEtuple = nElist1 ⇔ F) ∧ (nEtuple = nEhandle ⇔ F) ∧
  (nEtuple = nEcomp ⇔ F) ∧ (nEtuple = nEbefore ⇔ F) ∧ (nEtuple = nEbase ⇔ F) ∧ (nEtuple = nEapp ⇔ F) ∧
  (nEtuple = nEadd ⇔ F) ∧ (nEtuple = nE ⇔ F) ∧ (nEtuple = nDtypeDecls ⇔ F) ∧ (nEtuple = nDtypeDecl ⇔ F) ∧
  (nEtuple = nDtypeCons ⇔ F) ∧ (nEtuple = nDecls ⇔ F) ∧ (nEtuple = nDecl ⇔ F) ∧ (nEtuple = nDconstructor ⇔ F) ∧
  (nEtuple = nDType ⇔ F) ∧ (nEtuple = nConstructorName ⇔ F) ∧ (nEtuple = nCompOps ⇔ F) ∧ (nEtuple = nAndFDecls ⇔ F) ∧
  (nEtuple = nAddOps ⇔ F) ∧ (nEseq = nEtuple ⇔ F) ∧ (nErel = nEtuple ⇔ F) ∧ (nEmult = nEtuple ⇔ F) ∧
  (nElogicOR = nEtuple ⇔ F) ∧ (nElogicAND = nEtuple ⇔ F) ∧ (nEliteral = nEtuple ⇔ F) ∧ (nElistop = nEtuple ⇔ F) ∧
  (nElist2 = nEtuple ⇔ F) ∧ (nElist1 = nEtuple ⇔ F) ∧ (nEhandle = nEtuple ⇔ F) ∧ (nEcomp = nEtuple ⇔ F) ∧
  (nEbefore = nEtuple ⇔ F) ∧ (nEbase = nEtuple ⇔ F) ∧ (nEapp = nEtuple ⇔ F) ∧ (nEadd = nEtuple ⇔ F) ∧
  (nE = nEtuple ⇔ F) ∧ (nDtypeDecls = nEtuple ⇔ F) ∧ (nDtypeDecl = nEtuple ⇔ F) ∧ (nDtypeCons = nEtuple ⇔ F) ∧
  (nDecls = nEtuple ⇔ F) ∧ (nDecl = nEtuple ⇔ F) ∧ (nDconstructor = nEtuple ⇔ F) ∧ (nDType = nEtuple ⇔ F) ∧
  (nConstructorName = nEtuple ⇔ F) ∧ (nCompOps = nEtuple ⇔ F) ∧ (nAndFDecls = nEtuple ⇔ F) ∧ (nAddOps = nEtuple ⇔ F) ∧
  (nEseq = nErel ⇔ F) ∧ (nEseq = nEmult ⇔ F) ∧ (nEseq = nElogicOR ⇔ F) ∧ (nEseq = nElogicAND ⇔ F) ∧
  (nEseq = nEliteral ⇔ F) ∧ (nEseq = nElistop ⇔ F) ∧ (nEseq = nElist2 ⇔ F) ∧ (nEseq = nElist1 ⇔ F) ∧
  (nEseq = nEhandle ⇔ F) ∧ (nEseq = nEcomp ⇔ F) ∧ (nEseq = nEbefore ⇔ F) ∧ (nEseq = nEbase ⇔ F) ∧ (nEseq = nEapp ⇔ F) ∧
  (nEseq = nEadd ⇔ F) ∧ (nEseq = nE ⇔ F) ∧ (nEseq = nDtypeDecls ⇔ F) ∧ (nEseq = nDtypeDecl ⇔ F) ∧
  (nEseq = nDtypeCons ⇔ F) ∧ (nEseq = nDecls ⇔ F) ∧ (nEseq = nDecl ⇔ F) ∧ (nEseq = nDconstructor ⇔ F) ∧
  (nEseq = nDType ⇔ F) ∧ (nEseq = nConstructorName ⇔ F) ∧ (nEseq = nCompOps ⇔ F) ∧ (nEseq = nAndFDecls ⇔ F) ∧
  (nEseq = nAddOps ⇔ F) ∧ (nErel = nEseq ⇔ F) ∧ (nEmult = nEseq ⇔ F) ∧ (nElogicOR = nEseq ⇔ F) ∧
  (nElogicAND = nEseq ⇔ F) ∧ (nEliteral = nEseq ⇔ F) ∧ (nElistop = nEseq ⇔ F) ∧ (nElist2 = nEseq ⇔ F) ∧
  (nElist1 = nEseq ⇔ F) ∧ (nEhandle = nEseq ⇔ F) ∧ (nEcomp = nEseq ⇔ F) ∧ (nEbefore = nEseq ⇔ F) ∧
  (nEbase = nEseq ⇔ F) ∧ (nEapp = nEseq ⇔ F) ∧ (nEadd = nEseq ⇔ F) ∧ (nE = nEseq ⇔ F) ∧ (nDtypeDecls = nEseq ⇔ F) ∧
  (nDtypeDecl = nEseq ⇔ F) ∧ (nDtypeCons = nEseq ⇔ F) ∧ (nDecls = nEseq ⇔ F) ∧ (nDecl = nEseq ⇔ F) ∧
  (nDconstructor = nEseq ⇔ F) ∧ (nDType = nEseq ⇔ F) ∧ (nConstructorName = nEseq ⇔ F) ∧ (nCompOps = nEseq ⇔ F) ∧
  (nAndFDecls = nEseq ⇔ F) ∧ (nAddOps = nEseq ⇔ F) ∧ (nErel = nEmult ⇔ F) ∧ (nErel = nElogicOR ⇔ F) ∧
  (nErel = nElogicAND ⇔ F) ∧ (nErel = nEliteral ⇔ F) ∧ (nErel = nElistop ⇔ F) ∧ (nErel = nElist2 ⇔ F) ∧
  (nErel = nElist1 ⇔ F) ∧ (nErel = nEhandle ⇔ F) ∧ (nErel = nEcomp ⇔ F) ∧ (nErel = nEbefore ⇔ F) ∧
  (nErel = nEbase ⇔ F) ∧ (nErel = nEapp ⇔ F) ∧ (nErel = nEadd ⇔ F) ∧ (nErel = nE ⇔ F) ∧ (nErel = nDtypeDecls ⇔ F) ∧
  (nErel = nDtypeDecl ⇔ F) ∧ (nErel = nDtypeCons ⇔ F) ∧ (nErel = nDecls ⇔ F) ∧ (nErel = nDecl ⇔ F) ∧
  (nErel = nDconstructor ⇔ F) ∧ (nErel = nDType ⇔ F) ∧ (nErel = nConstructorName ⇔ F) ∧ (nErel = nCompOps ⇔ F) ∧
  (nErel = nAndFDecls ⇔ F) ∧ (nErel = nAddOps ⇔ F) ∧ (nEmult = nErel ⇔ F) ∧ (nElogicOR = nErel ⇔ F) ∧
  (nElogicAND = nErel ⇔ F) ∧ (nEliteral = nErel ⇔ F) ∧ (nElistop = nErel ⇔ F) ∧ (nElist2 = nErel ⇔ F) ∧
  (nElist1 = nErel ⇔ F) ∧ (nEhandle = nErel ⇔ F) ∧ (nEcomp = nErel ⇔ F) ∧ (nEbefore = nErel ⇔ F) ∧
  (nEbase = nErel ⇔ F) ∧ (nEapp = nErel ⇔ F) ∧ (nEadd = nErel ⇔ F) ∧ (nE = nErel ⇔ F) ∧ (nDtypeDecls = nErel ⇔ F) ∧
  (nDtypeDecl = nErel ⇔ F) ∧ (nDtypeCons = nErel ⇔ F) ∧ (nDecls = nErel ⇔ F) ∧ (nDecl = nErel ⇔ F) ∧
  (nDconstructor = nErel ⇔ F) ∧ (nDType = nErel ⇔ F) ∧ (nConstructorName = nErel ⇔ F) ∧ (nCompOps = nErel ⇔ F) ∧
  (nAndFDecls = nErel ⇔ F) ∧ (nAddOps = nErel ⇔ F) ∧ (nEmult = nElogicOR ⇔ F) ∧ (nEmult = nElogicAND ⇔ F) ∧
  (nEmult = nEliteral ⇔ F) ∧ (nEmult = nElistop ⇔ F) ∧ (nEmult = nElist2 ⇔ F) ∧ (nEmult = nElist1 ⇔ F) ∧
  (nEmult = nEhandle ⇔ F) ∧ (nEmult = nEcomp ⇔ F) ∧ (nEmult = nEbefore ⇔ F) ∧ (nEmult = nEbase ⇔ F) ∧
  (nEmult = nEapp ⇔ F) ∧ (nEmult = nEadd ⇔ F) ∧ (nEmult = nE ⇔ F) ∧ (nEmult = nDtypeDecls ⇔ F) ∧
  (nEmult = nDtypeDecl ⇔ F) ∧ (nEmult = nDtypeCons ⇔ F) ∧ (nEmult = nDecls ⇔ F) ∧ (nEmult = nDecl ⇔ F) ∧
  (nEmult = nDconstructor ⇔ F) ∧ (nEmult = nDType ⇔ F) ∧ (nEmult = nConstructorName ⇔ F) ∧ (nEmult = nCompOps ⇔ F) ∧
  (nEmult = nAndFDecls ⇔ F) ∧ (nEmult = nAddOps ⇔ F) ∧ (nElogicOR = nEmult ⇔ F) ∧ (nElogicAND = nEmult ⇔ F) ∧
  (nEliteral = nEmult ⇔ F) ∧ (nElistop = nEmult ⇔ F) ∧ (nElist2 = nEmult ⇔ F) ∧ (nElist1 = nEmult ⇔ F) ∧
  (nEhandle = nEmult ⇔ F) ∧ (nEcomp = nEmult ⇔ F) ∧ (nEbefore = nEmult ⇔ F) ∧ (nEbase = nEmult ⇔ F) ∧
  (nEapp = nEmult ⇔ F) ∧ (nEadd = nEmult ⇔ F) ∧ (nE = nEmult ⇔ F) ∧ (nDtypeDecls = nEmult ⇔ F) ∧
  (nDtypeDecl = nEmult ⇔ F) ∧ (nDtypeCons = nEmult ⇔ F) ∧ (nDecls = nEmult ⇔ F) ∧ (nDecl = nEmult ⇔ F) ∧
  (nDconstructor = nEmult ⇔ F) ∧ (nDType = nEmult ⇔ F) ∧ (nConstructorName = nEmult ⇔ F) ∧ (nCompOps = nEmult ⇔ F) ∧
  (nAndFDecls = nEmult ⇔ F) ∧ (nAddOps = nEmult ⇔ F) ∧ (nElogicOR = nElogicAND ⇔ F) ∧ (nElogicOR = nEliteral ⇔ F) ∧
  (nElogicOR = nElistop ⇔ F) ∧ (nElogicOR = nElist2 ⇔ F) ∧ (nElogicOR = nElist1 ⇔ F) ∧ (nElogicOR = nEhandle ⇔ F) ∧
  (nElogicOR = nEcomp ⇔ F) ∧ (nElogicOR = nEbefore ⇔ F) ∧ (nElogicOR = nEbase ⇔ F) ∧ (nElogicOR = nEapp ⇔ F) ∧
  (nElogicOR = nEadd ⇔ F) ∧ (nElogicOR = nE ⇔ F) ∧ (nElogicOR = nDtypeDecls ⇔ F) ∧ (nElogicOR = nDtypeDecl ⇔ F) ∧
  (nElogicOR = nDtypeCons ⇔ F) ∧ (nElogicOR = nDecls ⇔ F) ∧ (nElogicOR = nDecl ⇔ F) ∧ (nElogicOR = nDconstructor ⇔ F) ∧
  (nElogicOR = nDType ⇔ F) ∧ (nElogicOR = nConstructorName ⇔ F) ∧ (nElogicOR = nCompOps ⇔ F) ∧
  (nElogicOR = nAndFDecls ⇔ F) ∧ (nElogicOR = nAddOps ⇔ F) ∧ (nElogicAND = nElogicOR ⇔ F) ∧
  (nEliteral = nElogicOR ⇔ F) ∧ (nElistop = nElogicOR ⇔ F) ∧ (nElist2 = nElogicOR ⇔ F) ∧ (nElist1 = nElogicOR ⇔ F) ∧
  (nEhandle = nElogicOR ⇔ F) ∧ (nEcomp = nElogicOR ⇔ F) ∧ (nEbefore = nElogicOR ⇔ F) ∧ (nEbase = nElogicOR ⇔ F) ∧
  (nEapp = nElogicOR ⇔ F) ∧ (nEadd = nElogicOR ⇔ F) ∧ (nE = nElogicOR ⇔ F) ∧ (nDtypeDecls = nElogicOR ⇔ F) ∧
  (nDtypeDecl = nElogicOR ⇔ F) ∧ (nDtypeCons = nElogicOR ⇔ F) ∧ (nDecls = nElogicOR ⇔ F) ∧ (nDecl = nElogicOR ⇔ F) ∧
  (nDconstructor = nElogicOR ⇔ F) ∧ (nDType = nElogicOR ⇔ F) ∧ (nConstructorName = nElogicOR ⇔ F) ∧
  (nCompOps = nElogicOR ⇔ F) ∧ (nAndFDecls = nElogicOR ⇔ F) ∧ (nAddOps = nElogicOR ⇔ F) ∧ (nElogicAND = nEliteral ⇔ F) ∧
  (nElogicAND = nElistop ⇔ F) ∧ (nElogicAND = nElist2 ⇔ F) ∧ (nElogicAND = nElist1 ⇔ F) ∧ (nElogicAND = nEhandle ⇔ F) ∧
  (nElogicAND = nEcomp ⇔ F) ∧ (nElogicAND = nEbefore ⇔ F) ∧ (nElogicAND = nEbase ⇔ F) ∧ (nElogicAND = nEapp ⇔ F) ∧
  (nElogicAND = nEadd ⇔ F) ∧ (nElogicAND = nE ⇔ F) ∧ (nElogicAND = nDtypeDecls ⇔ F) ∧ (nElogicAND = nDtypeDecl ⇔ F) ∧
  (nElogicAND = nDtypeCons ⇔ F) ∧ (nElogicAND = nDecls ⇔ F) ∧ (nElogicAND = nDecl ⇔ F) ∧
  (nElogicAND = nDconstructor ⇔ F) ∧ (nElogicAND = nDType ⇔ F) ∧ (nElogicAND = nConstructorName ⇔ F) ∧
  (nElogicAND = nCompOps ⇔ F) ∧ (nElogicAND = nAndFDecls ⇔ F) ∧ (nElogicAND = nAddOps ⇔ F) ∧
  (nEliteral = nElogicAND ⇔ F) ∧ (nElistop = nElogicAND ⇔ F) ∧ (nElist2 = nElogicAND ⇔ F) ∧ (nElist1 = nElogicAND ⇔ F) ∧
  (nEhandle = nElogicAND ⇔ F) ∧ (nEcomp = nElogicAND ⇔ F) ∧ (nEbefore = nElogicAND ⇔ F) ∧ (nEbase = nElogicAND ⇔ F) ∧
  (nEapp = nElogicAND ⇔ F) ∧ (nEadd = nElogicAND ⇔ F) ∧ (nE = nElogicAND ⇔ F) ∧ (nDtypeDecls = nElogicAND ⇔ F) ∧
  (nDtypeDecl = nElogicAND ⇔ F) ∧ (nDtypeCons = nElogicAND ⇔ F) ∧ (nDecls = nElogicAND ⇔ F) ∧ (nDecl = nElogicAND ⇔ F) ∧
  (nDconstructor = nElogicAND ⇔ F) ∧ (nDType = nElogicAND ⇔ F) ∧ (nConstructorName = nElogicAND ⇔ F) ∧
  (nCompOps = nElogicAND ⇔ F) ∧ (nAndFDecls = nElogicAND ⇔ F) ∧ (nAddOps = nElogicAND ⇔ F) ∧
  (nEliteral = nElistop ⇔ F) ∧ (nEliteral = nElist2 ⇔ F) ∧ (nEliteral = nElist1 ⇔ F) ∧ (nEliteral = nEhandle ⇔ F) ∧
  (nEliteral = nEcomp ⇔ F) ∧ (nEliteral = nEbefore ⇔ F) ∧ (nEliteral = nEbase ⇔ F) ∧ (nEliteral = nEapp ⇔ F) ∧
  (nEliteral = nEadd ⇔ F) ∧ (nEliteral = nE ⇔ F) ∧ (nEliteral = nDtypeDecls ⇔ F) ∧ (nEliteral = nDtypeDecl ⇔ F) ∧
  (nEliteral = nDtypeCons ⇔ F) ∧ (nEliteral = nDecls ⇔ F) ∧ (nEliteral = nDecl ⇔ F) ∧ (nEliteral = nDconstructor ⇔ F) ∧
  (nEliteral = nDType ⇔ F) ∧ (nEliteral = nConstructorName ⇔ F) ∧ (nEliteral = nCompOps ⇔ F) ∧
  (nEliteral = nAndFDecls ⇔ F) ∧ (nEliteral = nAddOps ⇔ F) ∧ (nElistop = nEliteral ⇔ F) ∧ (nElist2 = nEliteral ⇔ F) ∧
  (nElist1 = nEliteral ⇔ F) ∧ (nEhandle = nEliteral ⇔ F) ∧ (nEcomp = nEliteral ⇔ F) ∧ (nEbefore = nEliteral ⇔ F) ∧
  (nEbase = nEliteral ⇔ F) ∧ (nEapp = nEliteral ⇔ F) ∧ (nEadd = nEliteral ⇔ F) ∧ (nE = nEliteral ⇔ F) ∧
  (nDtypeDecls = nEliteral ⇔ F) ∧ (nDtypeDecl = nEliteral ⇔ F) ∧ (nDtypeCons = nEliteral ⇔ F) ∧
  (nDecls = nEliteral ⇔ F) ∧ (nDecl = nEliteral ⇔ F) ∧ (nDconstructor = nEliteral ⇔ F) ∧ (nDType = nEliteral ⇔ F) ∧
  (nConstructorName = nEliteral ⇔ F) ∧ (nCompOps = nEliteral ⇔ F) ∧ (nAndFDecls = nEliteral ⇔ F) ∧
  (nAddOps = nEliteral ⇔ F) ∧ (nElistop = nElist2 ⇔ F) ∧ (nElistop = nElist1 ⇔ F) ∧ (nElistop = nEhandle ⇔ F) ∧
  (nElistop = nEcomp ⇔ F) ∧ (nElistop = nEbefore ⇔ F) ∧ (nElistop = nEbase ⇔ F) ∧ (nElistop = nEapp ⇔ F) ∧
  (nElistop = nEadd ⇔ F) ∧ (nElistop = nE ⇔ F) ∧ (nElistop = nDtypeDecls ⇔ F) ∧ (nElistop = nDtypeDecl ⇔ F) ∧
  (nElistop = nDtypeCons ⇔ F) ∧ (nElistop = nDecls ⇔ F) ∧ (nElistop = nDecl ⇔ F) ∧ (nElistop = nDconstructor ⇔ F) ∧
  (nElistop = nDType ⇔ F) ∧ (nElistop = nConstructorName ⇔ F) ∧ (nElistop = nCompOps ⇔ F) ∧
  (nElistop = nAndFDecls ⇔ F) ∧ (nElistop = nAddOps ⇔ F) ∧ (nElist2 = nElistop ⇔ F) ∧ (nElist1 = nElistop ⇔ F) ∧
  (nEhandle = nElistop ⇔ F) ∧ (nEcomp = nElistop ⇔ F) ∧ (nEbefore = nElistop ⇔ F) ∧ (nEbase = nElistop ⇔ F) ∧
  (nEapp = nElistop ⇔ F) ∧ (nEadd = nElistop ⇔ F) ∧ (nE = nElistop ⇔ F) ∧ (nDtypeDecls = nElistop ⇔ F) ∧
  (nDtypeDecl = nElistop ⇔ F) ∧ (nDtypeCons = nElistop ⇔ F) ∧ (nDecls = nElistop ⇔ F) ∧ (nDecl = nElistop ⇔ F) ∧
  (nDconstructor = nElistop ⇔ F) ∧ (nDType = nElistop ⇔ F) ∧ (nConstructorName = nElistop ⇔ F) ∧
  (nCompOps = nElistop ⇔ F) ∧ (nAndFDecls = nElistop ⇔ F) ∧ (nAddOps = nElistop ⇔ F) ∧ (nElist2 = nElist1 ⇔ F) ∧
  (nElist2 = nEhandle ⇔ F) ∧ (nElist2 = nEcomp ⇔ F) ∧ (nElist2 = nEbefore ⇔ F) ∧ (nElist2 = nEbase ⇔ F) ∧
  (nElist2 = nEapp ⇔ F) ∧ (nElist2 = nEadd ⇔ F) ∧ (nElist2 = nE ⇔ F) ∧ (nElist2 = nDtypeDecls ⇔ F) ∧
  (nElist2 = nDtypeDecl ⇔ F) ∧ (nElist2 = nDtypeCons ⇔ F) ∧ (nElist2 = nDecls ⇔ F) ∧ (nElist2 = nDecl ⇔ F) ∧
  (nElist2 = nDconstructor ⇔ F) ∧ (nElist2 = nDType ⇔ F) ∧ (nElist2 = nConstructorName ⇔ F) ∧ (nElist2 = nCompOps ⇔ F) ∧
  (nElist2 = nAndFDecls ⇔ F) ∧ (nElist2 = nAddOps ⇔ F) ∧ (nElist1 = nElist2 ⇔ F) ∧ (nEhandle = nElist2 ⇔ F) ∧
  (nEcomp = nElist2 ⇔ F) ∧ (nEbefore = nElist2 ⇔ F) ∧ (nEbase = nElist2 ⇔ F) ∧ (nEapp = nElist2 ⇔ F) ∧
  (nEadd = nElist2 ⇔ F) ∧ (nE = nElist2 ⇔ F) ∧ (nDtypeDecls = nElist2 ⇔ F) ∧ (nDtypeDecl = nElist2 ⇔ F) ∧
  (nDtypeCons = nElist2 ⇔ F) ∧ (nDecls = nElist2 ⇔ F) ∧ (nDecl = nElist2 ⇔ F) ∧ (nDconstructor = nElist2 ⇔ F) ∧
  (nDType = nElist2 ⇔ F) ∧ (nConstructorName = nElist2 ⇔ F) ∧ (nCompOps = nElist2 ⇔ F) ∧ (nAndFDecls = nElist2 ⇔ F) ∧
  (nAddOps = nElist2 ⇔ F) ∧ (nElist1 = nEhandle ⇔ F) ∧ (nElist1 = nEcomp ⇔ F) ∧ (nElist1 = nEbefore ⇔ F) ∧
  (nElist1 = nEbase ⇔ F) ∧ (nElist1 = nEapp ⇔ F) ∧ (nElist1 = nEadd ⇔ F) ∧ (nElist1 = nE ⇔ F) ∧
  (nElist1 = nDtypeDecls ⇔ F) ∧ (nElist1 = nDtypeDecl ⇔ F) ∧ (nElist1 = nDtypeCons ⇔ F) ∧ (nElist1 = nDecls ⇔ F) ∧
  (nElist1 = nDecl ⇔ F) ∧ (nElist1 = nDconstructor ⇔ F) ∧ (nElist1 = nDType ⇔ F) ∧ (nElist1 = nConstructorName ⇔ F) ∧
  (nElist1 = nCompOps ⇔ F) ∧ (nElist1 = nAndFDecls ⇔ F) ∧ (nElist1 = nAddOps ⇔ F) ∧ (nEhandle = nElist1 ⇔ F) ∧
  (nEcomp = nElist1 ⇔ F) ∧ (nEbefore = nElist1 ⇔ F) ∧ (nEbase = nElist1 ⇔ F) ∧ (nEapp = nElist1 ⇔ F) ∧
  (nEadd = nElist1 ⇔ F) ∧ (nE = nElist1 ⇔ F) ∧ (nDtypeDecls = nElist1 ⇔ F) ∧ (nDtypeDecl = nElist1 ⇔ F) ∧
  (nDtypeCons = nElist1 ⇔ F) ∧ (nDecls = nElist1 ⇔ F) ∧ (nDecl = nElist1 ⇔ F) ∧ (nDconstructor = nElist1 ⇔ F) ∧
  (nDType = nElist1 ⇔ F) ∧ (nConstructorName = nElist1 ⇔ F) ∧ (nCompOps = nElist1 ⇔ F) ∧ (nAndFDecls = nElist1 ⇔ F) ∧
  (nAddOps = nElist1 ⇔ F) ∧ (nEhandle = nEcomp ⇔ F) ∧ (nEhandle = nEbefore ⇔ F) ∧ (nEhandle = nEbase ⇔ F) ∧
  (nEhandle = nEapp ⇔ F) ∧ (nEhandle = nEadd ⇔ F) ∧ (nEhandle = nE ⇔ F) ∧ (nEhandle = nDtypeDecls ⇔ F) ∧
  (nEhandle = nDtypeDecl ⇔ F) ∧ (nEhandle = nDtypeCons ⇔ F) ∧ (nEhandle = nDecls ⇔ F) ∧ (nEhandle = nDecl ⇔ F) ∧
  (nEhandle = nDconstructor ⇔ F) ∧ (nEhandle = nDType ⇔ F) ∧ (nEhandle = nConstructorName ⇔ F) ∧
  (nEhandle = nCompOps ⇔ F) ∧ (nEhandle = nAndFDecls ⇔ F) ∧ (nEhandle = nAddOps ⇔ F) ∧ (nEcomp = nEhandle ⇔ F) ∧
  (nEbefore = nEhandle ⇔ F) ∧ (nEbase = nEhandle ⇔ F) ∧ (nEapp = nEhandle ⇔ F) ∧ (nEadd = nEhandle ⇔ F) ∧
  (nE = nEhandle ⇔ F) ∧ (nDtypeDecls = nEhandle ⇔ F) ∧ (nDtypeDecl = nEhandle ⇔ F) ∧ (nDtypeCons = nEhandle ⇔ F) ∧
  (nDecls = nEhandle ⇔ F) ∧ (nDecl = nEhandle ⇔ F) ∧ (nDconstructor = nEhandle ⇔ F) ∧ (nDType = nEhandle ⇔ F) ∧
  (nConstructorName = nEhandle ⇔ F) ∧ (nCompOps = nEhandle ⇔ F) ∧ (nAndFDecls = nEhandle ⇔ F) ∧
  (nAddOps = nEhandle ⇔ F) ∧ (nEcomp = nEbefore ⇔ F) ∧ (nEcomp = nEbase ⇔ F) ∧ (nEcomp = nEapp ⇔ F) ∧
  (nEcomp = nEadd ⇔ F) ∧ (nEcomp = nE ⇔ F) ∧ (nEcomp = nDtypeDecls ⇔ F) ∧ (nEcomp = nDtypeDecl ⇔ F) ∧
  (nEcomp = nDtypeCons ⇔ F) ∧ (nEcomp = nDecls ⇔ F) ∧ (nEcomp = nDecl ⇔ F) ∧ (nEcomp = nDconstructor ⇔ F) ∧
  (nEcomp = nDType ⇔ F) ∧ (nEcomp = nConstructorName ⇔ F) ∧ (nEcomp = nCompOps ⇔ F) ∧ (nEcomp = nAndFDecls ⇔ F) ∧
  (nEcomp = nAddOps ⇔ F) ∧ (nEbefore = nEcomp ⇔ F) ∧ (nEbase = nEcomp ⇔ F) ∧ (nEapp = nEcomp ⇔ F) ∧
  (nEadd = nEcomp ⇔ F) ∧ (nE = nEcomp ⇔ F) ∧ (nDtypeDecls = nEcomp ⇔ F) ∧ (nDtypeDecl = nEcomp ⇔ F) ∧
  (nDtypeCons = nEcomp ⇔ F) ∧ (nDecls = nEcomp ⇔ F) ∧ (nDecl = nEcomp ⇔ F) ∧ (nDconstructor = nEcomp ⇔ F) ∧
  (nDType = nEcomp ⇔ F) ∧ (nConstructorName = nEcomp ⇔ F) ∧ (nCompOps = nEcomp ⇔ F) ∧ (nAndFDecls = nEcomp ⇔ F) ∧
  (nAddOps = nEcomp ⇔ F) ∧ (nEbefore = nEbase ⇔ F) ∧ (nEbefore = nEapp ⇔ F) ∧ (nEbefore = nEadd ⇔ F) ∧
  (nEbefore = nE ⇔ F) ∧ (nEbefore = nDtypeDecls ⇔ F) ∧ (nEbefore = nDtypeDecl ⇔ F) ∧ (nEbefore = nDtypeCons ⇔ F) ∧
  (nEbefore = nDecls ⇔ F) ∧ (nEbefore = nDecl ⇔ F) ∧ (nEbefore = nDconstructor ⇔ F) ∧ (nEbefore = nDType ⇔ F) ∧
  (nEbefore = nConstructorName ⇔ F) ∧ (nEbefore = nCompOps ⇔ F) ∧ (nEbefore = nAndFDecls ⇔ F) ∧
  (nEbefore = nAddOps ⇔ F) ∧ (nEbase = nEbefore ⇔ F) ∧ (nEapp = nEbefore ⇔ F) ∧ (nEadd = nEbefore ⇔ F) ∧
  (nE = nEbefore ⇔ F) ∧ (nDtypeDecls = nEbefore ⇔ F) ∧ (nDtypeDecl = nEbefore ⇔ F) ∧ (nDtypeCons = nEbefore ⇔ F) ∧
  (nDecls = nEbefore ⇔ F) ∧ (nDecl = nEbefore ⇔ F) ∧ (nDconstructor = nEbefore ⇔ F) ∧ (nDType = nEbefore ⇔ F) ∧
  (nConstructorName = nEbefore ⇔ F) ∧ (nCompOps = nEbefore ⇔ F) ∧ (nAndFDecls = nEbefore ⇔ F) ∧
  (nAddOps = nEbefore ⇔ F) ∧ (nEbase = nEapp ⇔ F) ∧ (nEbase = nEadd ⇔ F) ∧ (nEbase = nE ⇔ F) ∧
  (nEbase = nDtypeDecls ⇔ F) ∧ (nEbase = nDtypeDecl ⇔ F) ∧ (nEbase = nDtypeCons ⇔ F) ∧ (nEbase = nDecls ⇔ F) ∧
  (nEbase = nDecl ⇔ F) ∧ (nEbase = nDconstructor ⇔ F) ∧ (nEbase = nDType ⇔ F) ∧ (nEbase = nConstructorName ⇔ F) ∧
  (nEbase = nCompOps ⇔ F) ∧ (nEbase = nAndFDecls ⇔ F) ∧ (nEbase = nAddOps ⇔ F) ∧ (nEapp = nEbase ⇔ F) ∧
  (nEadd = nEbase ⇔ F) ∧ (nE = nEbase ⇔ F) ∧ (nDtypeDecls = nEbase ⇔ F) ∧ (nDtypeDecl = nEbase ⇔ F) ∧
  (nDtypeCons = nEbase ⇔ F) ∧ (nDecls = nEbase ⇔ F) ∧ (nDecl = nEbase ⇔ F) ∧ (nDconstructor = nEbase ⇔ F) ∧
  (nDType = nEbase ⇔ F) ∧ (nConstructorName = nEbase ⇔ F) ∧ (nCompOps = nEbase ⇔ F) ∧ (nAndFDecls = nEbase ⇔ F) ∧
  (nAddOps = nEbase ⇔ F) ∧ (nEapp = nEadd ⇔ F) ∧ (nEapp = nE ⇔ F) ∧ (nEapp = nDtypeDecls ⇔ F) ∧
  (nEapp = nDtypeDecl ⇔ F) ∧ (nEapp = nDtypeCons ⇔ F) ∧ (nEapp = nDecls ⇔ F) ∧ (nEapp = nDecl ⇔ F) ∧
  (nEapp = nDconstructor ⇔ F) ∧ (nEapp = nDType ⇔ F) ∧ (nEapp = nConstructorName ⇔ F) ∧ (nEapp = nCompOps ⇔ F) ∧
  (nEapp = nAndFDecls ⇔ F) ∧ (nEapp = nAddOps ⇔ F) ∧ (nEadd = nEapp ⇔ F) ∧ (nE = nEapp ⇔ F) ∧
  (nDtypeDecls = nEapp ⇔ F) ∧ (nDtypeDecl = nEapp ⇔ F) ∧ (nDtypeCons = nEapp ⇔ F) ∧ (nDecls = nEapp ⇔ F) ∧
  (nDecl = nEapp ⇔ F) ∧ (nDconstructor = nEapp ⇔ F) ∧ (nDType = nEapp ⇔ F) ∧ (nConstructorName = nEapp ⇔ F) ∧
  (nCompOps = nEapp ⇔ F) ∧ (nAndFDecls = nEapp ⇔ F) ∧ (nAddOps = nEapp ⇔ F) ∧ (nEadd = nE ⇔ F) ∧
  (nEadd = nDtypeDecls ⇔ F) ∧ (nEadd = nDtypeDecl ⇔ F) ∧ (nEadd = nDtypeCons ⇔ F) ∧ (nEadd = nDecls ⇔ F) ∧
  (nEadd = nDecl ⇔ F) ∧ (nEadd = nDconstructor ⇔ F) ∧ (nEadd = nDType ⇔ F) ∧ (nEadd = nConstructorName ⇔ F) ∧
  (nEadd = nCompOps ⇔ F) ∧ (nEadd = nAndFDecls ⇔ F) ∧ (nEadd = nAddOps ⇔ F) ∧ (nE = nEadd ⇔ F) ∧
  (nDtypeDecls = nEadd ⇔ F) ∧ (nDtypeDecl = nEadd ⇔ F) ∧ (nDtypeCons = nEadd ⇔ F) ∧ (nDecls = nEadd ⇔ F) ∧
  (nDecl = nEadd ⇔ F) ∧ (nDconstructor = nEadd ⇔ F) ∧ (nDType = nEadd ⇔ F) ∧ (nConstructorName = nEadd ⇔ F) ∧
  (nCompOps = nEadd ⇔ F) ∧ (nAndFDecls = nEadd ⇔ F) ∧ (nAddOps = nEadd ⇔ F) ∧ (nE = nDtypeDecls ⇔ F) ∧
  (nE = nDtypeDecl ⇔ F) ∧ (nE = nDtypeCons ⇔ F) ∧ (nE = nDecls ⇔ F) ∧ (nE = nDecl ⇔ F) ∧ (nE = nDconstructor ⇔ F) ∧
  (nE = nDType ⇔ F) ∧ (nE = nConstructorName ⇔ F) ∧ (nE = nCompOps ⇔ F) ∧ (nE = nAndFDecls ⇔ F) ∧ (nE = nAddOps ⇔ F) ∧
  (nDtypeDecls = nE ⇔ F) ∧ (nDtypeDecl = nE ⇔ F) ∧ (nDtypeCons = nE ⇔ F) ∧ (nDecls = nE ⇔ F) ∧ (nDecl = nE ⇔ F) ∧
  (nDconstructor = nE ⇔ F) ∧ (nDType = nE ⇔ F) ∧ (nConstructorName = nE ⇔ F) ∧ (nCompOps = nE ⇔ F) ∧
  (nAndFDecls = nE ⇔ F) ∧ (nAddOps = nE ⇔ F) ∧ (nDtypeDecls = nDtypeDecl ⇔ F) ∧ (nDtypeDecls = nDtypeCons ⇔ F) ∧
  (nDtypeDecls = nDecls ⇔ F) ∧ (nDtypeDecls = nDecl ⇔ F) ∧ (nDtypeDecls = nDconstructor ⇔ F) ∧
  (nDtypeDecls = nDType ⇔ F) ∧ (nDtypeDecls = nConstructorName ⇔ F) ∧ (nDtypeDecls = nCompOps ⇔ F) ∧
  (nDtypeDecls = nAndFDecls ⇔ F) ∧ (nDtypeDecls = nAddOps ⇔ F) ∧ (nDtypeDecl = nDtypeDecls ⇔ F) ∧
  (nDtypeCons = nDtypeDecls ⇔ F) ∧ (nDecls = nDtypeDecls ⇔ F) ∧ (nDecl = nDtypeDecls ⇔ F) ∧
  (nDconstructor = nDtypeDecls ⇔ F) ∧ (nDType = nDtypeDecls ⇔ F) ∧ (nConstructorName = nDtypeDecls ⇔ F) ∧
  (nCompOps = nDtypeDecls ⇔ F) ∧ (nAndFDecls = nDtypeDecls ⇔ F) ∧ (nAddOps = nDtypeDecls ⇔ F) ∧
  (nDtypeDecl = nDtypeCons ⇔ F) ∧ (nDtypeDecl = nDecls ⇔ F) ∧ (nDtypeDecl = nDecl ⇔ F) ∧
  (nDtypeDecl = nDconstructor ⇔ F) ∧ (nDtypeDecl = nDType ⇔ F) ∧ (nDtypeDecl = nConstructorName ⇔ F) ∧
  (nDtypeDecl = nCompOps ⇔ F) ∧ (nDtypeDecl = nAndFDecls ⇔ F) ∧ (nDtypeDecl = nAddOps ⇔ F) ∧
  (nDtypeCons = nDtypeDecl ⇔ F) ∧ (nDecls = nDtypeDecl ⇔ F) ∧ (nDecl = nDtypeDecl ⇔ F) ∧
  (nDconstructor = nDtypeDecl ⇔ F) ∧ (nDType = nDtypeDecl ⇔ F) ∧ (nConstructorName = nDtypeDecl ⇔ F) ∧
  (nCompOps = nDtypeDecl ⇔ F) ∧ (nAndFDecls = nDtypeDecl ⇔ F) ∧ (nAddOps = nDtypeDecl ⇔ F) ∧ (nDtypeCons = nDecls ⇔ F) ∧
  (nDtypeCons = nDecl ⇔ F) ∧ (nDtypeCons = nDconstructor ⇔ F) ∧ (nDtypeCons = nDType ⇔ F) ∧
  (nDtypeCons = nConstructorName ⇔ F) ∧ (nDtypeCons = nCompOps ⇔ F) ∧ (nDtypeCons = nAndFDecls ⇔ F) ∧
  (nDtypeCons = nAddOps ⇔ F) ∧ (nDecls = nDtypeCons ⇔ F) ∧ (nDecl = nDtypeCons ⇔ F) ∧ (nDconstructor = nDtypeCons ⇔ F) ∧
  (nDType = nDtypeCons ⇔ F) ∧ (nConstructorName = nDtypeCons ⇔ F) ∧ (nCompOps = nDtypeCons ⇔ F) ∧
  (nAndFDecls = nDtypeCons ⇔ F) ∧ (nAddOps = nDtypeCons ⇔ F) ∧ (nDecls = nDecl ⇔ F) ∧ (nDecls = nDconstructor ⇔ F) ∧
  (nDecls = nDType ⇔ F) ∧ (nDecls = nConstructorName ⇔ F) ∧ (nDecls = nCompOps ⇔ F) ∧ (nDecls = nAndFDecls ⇔ F) ∧
  (nDecls = nAddOps ⇔ F) ∧ (nDecl = nDecls ⇔ F) ∧ (nDconstructor = nDecls ⇔ F) ∧ (nDType = nDecls ⇔ F) ∧
  (nConstructorName = nDecls ⇔ F) ∧ (nCompOps = nDecls ⇔ F) ∧ (nAndFDecls = nDecls ⇔ F) ∧ (nAddOps = nDecls ⇔ F) ∧
  (nDecl = nDconstructor ⇔ F) ∧ (nDecl = nDType ⇔ F) ∧ (nDecl = nConstructorName ⇔ F) ∧ (nDecl = nCompOps ⇔ F) ∧
  (nDecl = nAndFDecls ⇔ F) ∧ (nDecl = nAddOps ⇔ F) ∧ (nDconstructor = nDecl ⇔ F) ∧ (nDType = nDecl ⇔ F) ∧
  (nConstructorName = nDecl ⇔ F) ∧ (nCompOps = nDecl ⇔ F) ∧ (nAndFDecls = nDecl ⇔ F) ∧ (nAddOps = nDecl ⇔ F) ∧
  (nDconstructor = nDType ⇔ F) ∧ (nDconstructor = nConstructorName ⇔ F) ∧ (nDconstructor = nCompOps ⇔ F) ∧
  (nDconstructor = nAndFDecls ⇔ F) ∧ (nDconstructor = nAddOps ⇔ F) ∧ (nDType = nDconstructor ⇔ F) ∧
  (nConstructorName = nDconstructor ⇔ F) ∧ (nCompOps = nDconstructor ⇔ F) ∧ (nAndFDecls = nDconstructor ⇔ F) ∧
  (nAddOps = nDconstructor ⇔ F) ∧ (nDType = nConstructorName ⇔ F) ∧ (nDType = nCompOps ⇔ F) ∧
  (nDType = nAndFDecls ⇔ F) ∧ (nDType = nAddOps ⇔ F) ∧ (nConstructorName = nDType ⇔ F) ∧ (nCompOps = nDType ⇔ F) ∧
  (nAndFDecls = nDType ⇔ F) ∧ (nAddOps = nDType ⇔ F) ∧ (nConstructorName = nCompOps ⇔ F) ∧
  (nConstructorName = nAndFDecls ⇔ F) ∧ (nConstructorName = nAddOps ⇔ F) ∧ (nCompOps = nConstructorName ⇔ F) ∧
  (nAndFDecls = nConstructorName ⇔ F) ∧ (nAddOps = nConstructorName ⇔ F) ∧ (nCompOps = nAndFDecls ⇔ F) ∧
  (nCompOps = nAddOps ⇔ F) ∧ (nAndFDecls = nCompOps ⇔ F) ∧ (nAddOps = nCompOps ⇔ F) ∧ (nAndFDecls = nAddOps ⇔ F) ∧
  (nAddOps = nAndFDecls ⇔ F) -/
theorem nt_distinct_ths :
    let tail110 : Prop :=
      (MMLnonT.nDecls = MMLnonT.nAddOps ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nDecls ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nDecls ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nDecls ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nDecls ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nDecls ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nDecls ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nDecls ↔ False) ∧
      (MMLnonT.nDecl = MMLnonT.nDconstructor ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nDType ↔ False) ∧
      (MMLnonT.nDecl = MMLnonT.nConstructorName ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nCompOps ↔ False) ∧
      (MMLnonT.nDecl = MMLnonT.nAndFDecls ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nAddOps ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nDecl ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nDecl ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nDecl ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nDecl ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nDecl ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nDecl ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nDType ↔ False) ∧ (MMLnonT.nDconstructor = MMLnonT.nConstructorName ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nCompOps ↔ False) ∧ (MMLnonT.nDconstructor = MMLnonT.nAndFDecls ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nAddOps ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nDconstructor ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nDconstructor ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nDconstructor ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nDconstructor ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nDconstructor ↔ False) ∧
      (MMLnonT.nDType = MMLnonT.nConstructorName ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nCompOps ↔ False) ∧
      (MMLnonT.nDType = MMLnonT.nAndFDecls ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nAddOps ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nDType ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nDType ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nDType ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nDType ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nCompOps ↔ False) ∧ (MMLnonT.nConstructorName = MMLnonT.nAndFDecls ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nAddOps ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nConstructorName ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nConstructorName ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nConstructorName ↔ False) ∧
      (MMLnonT.nCompOps = MMLnonT.nAndFDecls ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nAddOps ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nCompOps ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nCompOps ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nAddOps ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nAndFDecls ↔ False)
    let tail109 : Prop :=
      (MMLnonT.nDtypeDecl = MMLnonT.nDtypeDecls ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nDtypeDecls ↔ False) ∧
      (MMLnonT.nDecls = MMLnonT.nDtypeDecls ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nDtypeDecls ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nDtypeDecls ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nDtypeDecls ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nDtypeDecls ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nDtypeDecls ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nDtypeDecls ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nDtypeDecls ↔ False) ∧
      (MMLnonT.nDtypeDecl = MMLnonT.nDtypeCons ↔ False) ∧ (MMLnonT.nDtypeDecl = MMLnonT.nDecls ↔ False) ∧
      (MMLnonT.nDtypeDecl = MMLnonT.nDecl ↔ False) ∧ (MMLnonT.nDtypeDecl = MMLnonT.nDconstructor ↔ False) ∧
      (MMLnonT.nDtypeDecl = MMLnonT.nDType ↔ False) ∧ (MMLnonT.nDtypeDecl = MMLnonT.nConstructorName ↔ False) ∧
      (MMLnonT.nDtypeDecl = MMLnonT.nCompOps ↔ False) ∧ (MMLnonT.nDtypeDecl = MMLnonT.nAndFDecls ↔ False) ∧
      (MMLnonT.nDtypeDecl = MMLnonT.nAddOps ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nDtypeDecl ↔ False) ∧
      (MMLnonT.nDecls = MMLnonT.nDtypeDecl ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nDtypeDecl ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nDtypeDecl ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nDtypeDecl ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nDtypeDecl ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nDtypeDecl ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nDtypeDecl ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nDtypeDecl ↔ False) ∧
      (MMLnonT.nDtypeCons = MMLnonT.nDecls ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nDecl ↔ False) ∧
      (MMLnonT.nDtypeCons = MMLnonT.nDconstructor ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nDType ↔ False) ∧
      (MMLnonT.nDtypeCons = MMLnonT.nConstructorName ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nCompOps ↔ False) ∧
      (MMLnonT.nDtypeCons = MMLnonT.nAndFDecls ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nAddOps ↔ False) ∧
      (MMLnonT.nDecls = MMLnonT.nDtypeCons ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nDtypeCons ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nDtypeCons ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nDtypeCons ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nDtypeCons ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nDtypeCons ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nDtypeCons ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nDtypeCons ↔ False) ∧
      (MMLnonT.nDecls = MMLnonT.nDecl ↔ False) ∧ (MMLnonT.nDecls = MMLnonT.nDconstructor ↔ False) ∧
      (MMLnonT.nDecls = MMLnonT.nDType ↔ False) ∧ (MMLnonT.nDecls = MMLnonT.nConstructorName ↔ False) ∧
      (MMLnonT.nDecls = MMLnonT.nCompOps ↔ False) ∧ (MMLnonT.nDecls = MMLnonT.nAndFDecls ↔ False) ∧
      tail110
    let tail108 : Prop :=
      (MMLnonT.nEadd = MMLnonT.nDconstructor ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nDType ↔ False) ∧
      (MMLnonT.nEadd = MMLnonT.nConstructorName ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nCompOps ↔ False) ∧
      (MMLnonT.nEadd = MMLnonT.nAndFDecls ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nAddOps ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nEadd ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nEadd ↔ False) ∧
      (MMLnonT.nDtypeDecl = MMLnonT.nEadd ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nEadd ↔ False) ∧
      (MMLnonT.nDecls = MMLnonT.nEadd ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nEadd ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nEadd ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nEadd ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nEadd ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nEadd ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nEadd ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nEadd ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nDtypeDecls ↔ False) ∧ (MMLnonT.nE = MMLnonT.nDtypeDecl ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nDtypeCons ↔ False) ∧ (MMLnonT.nE = MMLnonT.nDecls ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nDecl ↔ False) ∧ (MMLnonT.nE = MMLnonT.nDconstructor ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nDType ↔ False) ∧ (MMLnonT.nE = MMLnonT.nConstructorName ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nCompOps ↔ False) ∧ (MMLnonT.nE = MMLnonT.nAndFDecls ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nAddOps ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nE ↔ False) ∧
      (MMLnonT.nDtypeDecl = MMLnonT.nE ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nE ↔ False) ∧
      (MMLnonT.nDecls = MMLnonT.nE ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nE ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nE ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nE ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nE ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nE ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nE ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nE ↔ False) ∧
      (MMLnonT.nDtypeDecls = MMLnonT.nDtypeDecl ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nDtypeCons ↔ False) ∧
      (MMLnonT.nDtypeDecls = MMLnonT.nDecls ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nDecl ↔ False) ∧
      (MMLnonT.nDtypeDecls = MMLnonT.nDconstructor ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nDType ↔ False) ∧
      (MMLnonT.nDtypeDecls = MMLnonT.nConstructorName ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nCompOps ↔ False) ∧
      (MMLnonT.nDtypeDecls = MMLnonT.nAndFDecls ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nAddOps ↔ False) ∧
      tail109
    let tail107 : Prop :=
      (MMLnonT.nEbase = MMLnonT.nConstructorName ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nCompOps ↔ False) ∧
      (MMLnonT.nEbase = MMLnonT.nAndFDecls ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nAddOps ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nEbase ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nEbase ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nEbase ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nEbase ↔ False) ∧
      (MMLnonT.nDtypeDecl = MMLnonT.nEbase ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nEbase ↔ False) ∧
      (MMLnonT.nDecls = MMLnonT.nEbase ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nEbase ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nEbase ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nEbase ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nEbase ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nEbase ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nEbase ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nEbase ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nEadd ↔ False) ∧ (MMLnonT.nEapp = MMLnonT.nE ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nDtypeDecls ↔ False) ∧ (MMLnonT.nEapp = MMLnonT.nDtypeDecl ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nDtypeCons ↔ False) ∧ (MMLnonT.nEapp = MMLnonT.nDecls ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nDecl ↔ False) ∧ (MMLnonT.nEapp = MMLnonT.nDconstructor ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nDType ↔ False) ∧ (MMLnonT.nEapp = MMLnonT.nConstructorName ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nCompOps ↔ False) ∧ (MMLnonT.nEapp = MMLnonT.nAndFDecls ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nAddOps ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nEapp ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nEapp ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nEapp ↔ False) ∧
      (MMLnonT.nDtypeDecl = MMLnonT.nEapp ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nEapp ↔ False) ∧
      (MMLnonT.nDecls = MMLnonT.nEapp ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nEapp ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nEapp ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nEapp ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nEapp ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nEapp ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nEapp ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nEapp ↔ False) ∧
      (MMLnonT.nEadd = MMLnonT.nE ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nDtypeDecls ↔ False) ∧
      (MMLnonT.nEadd = MMLnonT.nDtypeDecl ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nDtypeCons ↔ False) ∧
      (MMLnonT.nEadd = MMLnonT.nDecls ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nDecl ↔ False) ∧
      tail108
    let tail106 : Prop :=
      (MMLnonT.nDtypeDecl = MMLnonT.nEcomp ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nEcomp ↔ False) ∧
      (MMLnonT.nDecls = MMLnonT.nEcomp ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nEcomp ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nEcomp ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nEcomp ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nEcomp ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nEcomp ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nEcomp ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nEcomp ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nEbase ↔ False) ∧ (MMLnonT.nEbefore = MMLnonT.nEapp ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nEadd ↔ False) ∧ (MMLnonT.nEbefore = MMLnonT.nE ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nDtypeDecls ↔ False) ∧ (MMLnonT.nEbefore = MMLnonT.nDtypeDecl ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nDtypeCons ↔ False) ∧ (MMLnonT.nEbefore = MMLnonT.nDecls ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nDecl ↔ False) ∧ (MMLnonT.nEbefore = MMLnonT.nDconstructor ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nDType ↔ False) ∧ (MMLnonT.nEbefore = MMLnonT.nConstructorName ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nCompOps ↔ False) ∧ (MMLnonT.nEbefore = MMLnonT.nAndFDecls ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nAddOps ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nEbefore ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nEbefore ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nEbefore ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nEbefore ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nEbefore ↔ False) ∧
      (MMLnonT.nDtypeDecl = MMLnonT.nEbefore ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nEbefore ↔ False) ∧
      (MMLnonT.nDecls = MMLnonT.nEbefore ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nEbefore ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nEbefore ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nEbefore ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nEbefore ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nEbefore ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nEbefore ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nEbefore ↔ False) ∧
      (MMLnonT.nEbase = MMLnonT.nEapp ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nEadd ↔ False) ∧
      (MMLnonT.nEbase = MMLnonT.nE ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nDtypeDecls ↔ False) ∧
      (MMLnonT.nEbase = MMLnonT.nDtypeDecl ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nDtypeCons ↔ False) ∧
      (MMLnonT.nEbase = MMLnonT.nDecls ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nDecl ↔ False) ∧
      (MMLnonT.nEbase = MMLnonT.nDconstructor ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nDType ↔ False) ∧
      tail107
    let tail105 : Prop :=
      (MMLnonT.nEhandle = MMLnonT.nDtypeDecls ↔ False) ∧ (MMLnonT.nEhandle = MMLnonT.nDtypeDecl ↔ False) ∧
      (MMLnonT.nEhandle = MMLnonT.nDtypeCons ↔ False) ∧ (MMLnonT.nEhandle = MMLnonT.nDecls ↔ False) ∧
      (MMLnonT.nEhandle = MMLnonT.nDecl ↔ False) ∧ (MMLnonT.nEhandle = MMLnonT.nDconstructor ↔ False) ∧
      (MMLnonT.nEhandle = MMLnonT.nDType ↔ False) ∧ (MMLnonT.nEhandle = MMLnonT.nConstructorName ↔ False) ∧
      (MMLnonT.nEhandle = MMLnonT.nCompOps ↔ False) ∧ (MMLnonT.nEhandle = MMLnonT.nAndFDecls ↔ False) ∧
      (MMLnonT.nEhandle = MMLnonT.nAddOps ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nEhandle ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nEhandle ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nEhandle ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nEhandle ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nEhandle ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nEhandle ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nEhandle ↔ False) ∧
      (MMLnonT.nDtypeDecl = MMLnonT.nEhandle ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nEhandle ↔ False) ∧
      (MMLnonT.nDecls = MMLnonT.nEhandle ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nEhandle ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nEhandle ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nEhandle ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nEhandle ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nEhandle ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nEhandle ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nEhandle ↔ False) ∧
      (MMLnonT.nEcomp = MMLnonT.nEbefore ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nEbase ↔ False) ∧
      (MMLnonT.nEcomp = MMLnonT.nEapp ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nEadd ↔ False) ∧
      (MMLnonT.nEcomp = MMLnonT.nE ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nDtypeDecls ↔ False) ∧
      (MMLnonT.nEcomp = MMLnonT.nDtypeDecl ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nDtypeCons ↔ False) ∧
      (MMLnonT.nEcomp = MMLnonT.nDecls ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nDecl ↔ False) ∧
      (MMLnonT.nEcomp = MMLnonT.nDconstructor ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nDType ↔ False) ∧
      (MMLnonT.nEcomp = MMLnonT.nConstructorName ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nCompOps ↔ False) ∧
      (MMLnonT.nEcomp = MMLnonT.nAndFDecls ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nAddOps ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nEcomp ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nEcomp ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nEcomp ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nEcomp ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nEcomp ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nEcomp ↔ False) ∧
      tail106
    let tail104 : Prop :=
      (MMLnonT.nDecls = MMLnonT.nElist2 ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nElist2 ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nElist2 ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nElist2 ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nElist2 ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nElist2 ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nElist2 ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nElist2 ↔ False) ∧
      (MMLnonT.nElist1 = MMLnonT.nEhandle ↔ False) ∧ (MMLnonT.nElist1 = MMLnonT.nEcomp ↔ False) ∧
      (MMLnonT.nElist1 = MMLnonT.nEbefore ↔ False) ∧ (MMLnonT.nElist1 = MMLnonT.nEbase ↔ False) ∧
      (MMLnonT.nElist1 = MMLnonT.nEapp ↔ False) ∧ (MMLnonT.nElist1 = MMLnonT.nEadd ↔ False) ∧
      (MMLnonT.nElist1 = MMLnonT.nE ↔ False) ∧ (MMLnonT.nElist1 = MMLnonT.nDtypeDecls ↔ False) ∧
      (MMLnonT.nElist1 = MMLnonT.nDtypeDecl ↔ False) ∧ (MMLnonT.nElist1 = MMLnonT.nDtypeCons ↔ False) ∧
      (MMLnonT.nElist1 = MMLnonT.nDecls ↔ False) ∧ (MMLnonT.nElist1 = MMLnonT.nDecl ↔ False) ∧
      (MMLnonT.nElist1 = MMLnonT.nDconstructor ↔ False) ∧ (MMLnonT.nElist1 = MMLnonT.nDType ↔ False) ∧
      (MMLnonT.nElist1 = MMLnonT.nConstructorName ↔ False) ∧ (MMLnonT.nElist1 = MMLnonT.nCompOps ↔ False) ∧
      (MMLnonT.nElist1 = MMLnonT.nAndFDecls ↔ False) ∧ (MMLnonT.nElist1 = MMLnonT.nAddOps ↔ False) ∧
      (MMLnonT.nEhandle = MMLnonT.nElist1 ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nElist1 ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nElist1 ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nElist1 ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nElist1 ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nElist1 ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nElist1 ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nElist1 ↔ False) ∧
      (MMLnonT.nDtypeDecl = MMLnonT.nElist1 ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nElist1 ↔ False) ∧
      (MMLnonT.nDecls = MMLnonT.nElist1 ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nElist1 ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nElist1 ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nElist1 ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nElist1 ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nElist1 ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nElist1 ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nElist1 ↔ False) ∧
      (MMLnonT.nEhandle = MMLnonT.nEcomp ↔ False) ∧ (MMLnonT.nEhandle = MMLnonT.nEbefore ↔ False) ∧
      (MMLnonT.nEhandle = MMLnonT.nEbase ↔ False) ∧ (MMLnonT.nEhandle = MMLnonT.nEapp ↔ False) ∧
      (MMLnonT.nEhandle = MMLnonT.nEadd ↔ False) ∧ (MMLnonT.nEhandle = MMLnonT.nE ↔ False) ∧
      tail105
    let tail103 : Prop :=
      (MMLnonT.nElist2 = MMLnonT.nElistop ↔ False) ∧ (MMLnonT.nElist1 = MMLnonT.nElistop ↔ False) ∧
      (MMLnonT.nEhandle = MMLnonT.nElistop ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nElistop ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nElistop ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nElistop ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nElistop ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nElistop ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nElistop ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nElistop ↔ False) ∧
      (MMLnonT.nDtypeDecl = MMLnonT.nElistop ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nElistop ↔ False) ∧
      (MMLnonT.nDecls = MMLnonT.nElistop ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nElistop ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nElistop ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nElistop ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nElistop ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nElistop ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nElistop ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nElistop ↔ False) ∧
      (MMLnonT.nElist2 = MMLnonT.nElist1 ↔ False) ∧ (MMLnonT.nElist2 = MMLnonT.nEhandle ↔ False) ∧
      (MMLnonT.nElist2 = MMLnonT.nEcomp ↔ False) ∧ (MMLnonT.nElist2 = MMLnonT.nEbefore ↔ False) ∧
      (MMLnonT.nElist2 = MMLnonT.nEbase ↔ False) ∧ (MMLnonT.nElist2 = MMLnonT.nEapp ↔ False) ∧
      (MMLnonT.nElist2 = MMLnonT.nEadd ↔ False) ∧ (MMLnonT.nElist2 = MMLnonT.nE ↔ False) ∧
      (MMLnonT.nElist2 = MMLnonT.nDtypeDecls ↔ False) ∧ (MMLnonT.nElist2 = MMLnonT.nDtypeDecl ↔ False) ∧
      (MMLnonT.nElist2 = MMLnonT.nDtypeCons ↔ False) ∧ (MMLnonT.nElist2 = MMLnonT.nDecls ↔ False) ∧
      (MMLnonT.nElist2 = MMLnonT.nDecl ↔ False) ∧ (MMLnonT.nElist2 = MMLnonT.nDconstructor ↔ False) ∧
      (MMLnonT.nElist2 = MMLnonT.nDType ↔ False) ∧ (MMLnonT.nElist2 = MMLnonT.nConstructorName ↔ False) ∧
      (MMLnonT.nElist2 = MMLnonT.nCompOps ↔ False) ∧ (MMLnonT.nElist2 = MMLnonT.nAndFDecls ↔ False) ∧
      (MMLnonT.nElist2 = MMLnonT.nAddOps ↔ False) ∧ (MMLnonT.nElist1 = MMLnonT.nElist2 ↔ False) ∧
      (MMLnonT.nEhandle = MMLnonT.nElist2 ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nElist2 ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nElist2 ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nElist2 ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nElist2 ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nElist2 ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nElist2 ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nElist2 ↔ False) ∧
      (MMLnonT.nDtypeDecl = MMLnonT.nElist2 ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nElist2 ↔ False) ∧
      tail104
    let tail102 : Prop :=
      (MMLnonT.nEliteral = MMLnonT.nDtypeCons ↔ False) ∧ (MMLnonT.nEliteral = MMLnonT.nDecls ↔ False) ∧
      (MMLnonT.nEliteral = MMLnonT.nDecl ↔ False) ∧ (MMLnonT.nEliteral = MMLnonT.nDconstructor ↔ False) ∧
      (MMLnonT.nEliteral = MMLnonT.nDType ↔ False) ∧ (MMLnonT.nEliteral = MMLnonT.nConstructorName ↔ False) ∧
      (MMLnonT.nEliteral = MMLnonT.nCompOps ↔ False) ∧ (MMLnonT.nEliteral = MMLnonT.nAndFDecls ↔ False) ∧
      (MMLnonT.nEliteral = MMLnonT.nAddOps ↔ False) ∧ (MMLnonT.nElistop = MMLnonT.nEliteral ↔ False) ∧
      (MMLnonT.nElist2 = MMLnonT.nEliteral ↔ False) ∧ (MMLnonT.nElist1 = MMLnonT.nEliteral ↔ False) ∧
      (MMLnonT.nEhandle = MMLnonT.nEliteral ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nEliteral ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nEliteral ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nEliteral ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nEliteral ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nEliteral ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nEliteral ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nEliteral ↔ False) ∧
      (MMLnonT.nDtypeDecl = MMLnonT.nEliteral ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nEliteral ↔ False) ∧
      (MMLnonT.nDecls = MMLnonT.nEliteral ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nEliteral ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nEliteral ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nEliteral ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nEliteral ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nEliteral ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nEliteral ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nEliteral ↔ False) ∧
      (MMLnonT.nElistop = MMLnonT.nElist2 ↔ False) ∧ (MMLnonT.nElistop = MMLnonT.nElist1 ↔ False) ∧
      (MMLnonT.nElistop = MMLnonT.nEhandle ↔ False) ∧ (MMLnonT.nElistop = MMLnonT.nEcomp ↔ False) ∧
      (MMLnonT.nElistop = MMLnonT.nEbefore ↔ False) ∧ (MMLnonT.nElistop = MMLnonT.nEbase ↔ False) ∧
      (MMLnonT.nElistop = MMLnonT.nEapp ↔ False) ∧ (MMLnonT.nElistop = MMLnonT.nEadd ↔ False) ∧
      (MMLnonT.nElistop = MMLnonT.nE ↔ False) ∧ (MMLnonT.nElistop = MMLnonT.nDtypeDecls ↔ False) ∧
      (MMLnonT.nElistop = MMLnonT.nDtypeDecl ↔ False) ∧ (MMLnonT.nElistop = MMLnonT.nDtypeCons ↔ False) ∧
      (MMLnonT.nElistop = MMLnonT.nDecls ↔ False) ∧ (MMLnonT.nElistop = MMLnonT.nDecl ↔ False) ∧
      (MMLnonT.nElistop = MMLnonT.nDconstructor ↔ False) ∧ (MMLnonT.nElistop = MMLnonT.nDType ↔ False) ∧
      (MMLnonT.nElistop = MMLnonT.nConstructorName ↔ False) ∧ (MMLnonT.nElistop = MMLnonT.nCompOps ↔ False) ∧
      (MMLnonT.nElistop = MMLnonT.nAndFDecls ↔ False) ∧ (MMLnonT.nElistop = MMLnonT.nAddOps ↔ False) ∧
      tail103
    let tail101 : Prop :=
      (MMLnonT.nElogicAND = MMLnonT.nEbefore ↔ False) ∧ (MMLnonT.nElogicAND = MMLnonT.nEbase ↔ False) ∧
      (MMLnonT.nElogicAND = MMLnonT.nEapp ↔ False) ∧ (MMLnonT.nElogicAND = MMLnonT.nEadd ↔ False) ∧
      (MMLnonT.nElogicAND = MMLnonT.nE ↔ False) ∧ (MMLnonT.nElogicAND = MMLnonT.nDtypeDecls ↔ False) ∧
      (MMLnonT.nElogicAND = MMLnonT.nDtypeDecl ↔ False) ∧ (MMLnonT.nElogicAND = MMLnonT.nDtypeCons ↔ False) ∧
      (MMLnonT.nElogicAND = MMLnonT.nDecls ↔ False) ∧ (MMLnonT.nElogicAND = MMLnonT.nDecl ↔ False) ∧
      (MMLnonT.nElogicAND = MMLnonT.nDconstructor ↔ False) ∧ (MMLnonT.nElogicAND = MMLnonT.nDType ↔ False) ∧
      (MMLnonT.nElogicAND = MMLnonT.nConstructorName ↔ False) ∧ (MMLnonT.nElogicAND = MMLnonT.nCompOps ↔ False) ∧
      (MMLnonT.nElogicAND = MMLnonT.nAndFDecls ↔ False) ∧ (MMLnonT.nElogicAND = MMLnonT.nAddOps ↔ False) ∧
      (MMLnonT.nEliteral = MMLnonT.nElogicAND ↔ False) ∧ (MMLnonT.nElistop = MMLnonT.nElogicAND ↔ False) ∧
      (MMLnonT.nElist2 = MMLnonT.nElogicAND ↔ False) ∧ (MMLnonT.nElist1 = MMLnonT.nElogicAND ↔ False) ∧
      (MMLnonT.nEhandle = MMLnonT.nElogicAND ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nElogicAND ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nElogicAND ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nElogicAND ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nElogicAND ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nElogicAND ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nElogicAND ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nElogicAND ↔ False) ∧
      (MMLnonT.nDtypeDecl = MMLnonT.nElogicAND ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nElogicAND ↔ False) ∧
      (MMLnonT.nDecls = MMLnonT.nElogicAND ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nElogicAND ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nElogicAND ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nElogicAND ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nElogicAND ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nElogicAND ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nElogicAND ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nElogicAND ↔ False) ∧
      (MMLnonT.nEliteral = MMLnonT.nElistop ↔ False) ∧ (MMLnonT.nEliteral = MMLnonT.nElist2 ↔ False) ∧
      (MMLnonT.nEliteral = MMLnonT.nElist1 ↔ False) ∧ (MMLnonT.nEliteral = MMLnonT.nEhandle ↔ False) ∧
      (MMLnonT.nEliteral = MMLnonT.nEcomp ↔ False) ∧ (MMLnonT.nEliteral = MMLnonT.nEbefore ↔ False) ∧
      (MMLnonT.nEliteral = MMLnonT.nEbase ↔ False) ∧ (MMLnonT.nEliteral = MMLnonT.nEapp ↔ False) ∧
      (MMLnonT.nEliteral = MMLnonT.nEadd ↔ False) ∧ (MMLnonT.nEliteral = MMLnonT.nE ↔ False) ∧
      (MMLnonT.nEliteral = MMLnonT.nDtypeDecls ↔ False) ∧ (MMLnonT.nEliteral = MMLnonT.nDtypeDecl ↔ False) ∧
      tail102
    let tail100 : Prop :=
      (MMLnonT.nElogicOR = MMLnonT.nElistop ↔ False) ∧ (MMLnonT.nElogicOR = MMLnonT.nElist2 ↔ False) ∧
      (MMLnonT.nElogicOR = MMLnonT.nElist1 ↔ False) ∧ (MMLnonT.nElogicOR = MMLnonT.nEhandle ↔ False) ∧
      (MMLnonT.nElogicOR = MMLnonT.nEcomp ↔ False) ∧ (MMLnonT.nElogicOR = MMLnonT.nEbefore ↔ False) ∧
      (MMLnonT.nElogicOR = MMLnonT.nEbase ↔ False) ∧ (MMLnonT.nElogicOR = MMLnonT.nEapp ↔ False) ∧
      (MMLnonT.nElogicOR = MMLnonT.nEadd ↔ False) ∧ (MMLnonT.nElogicOR = MMLnonT.nE ↔ False) ∧
      (MMLnonT.nElogicOR = MMLnonT.nDtypeDecls ↔ False) ∧ (MMLnonT.nElogicOR = MMLnonT.nDtypeDecl ↔ False) ∧
      (MMLnonT.nElogicOR = MMLnonT.nDtypeCons ↔ False) ∧ (MMLnonT.nElogicOR = MMLnonT.nDecls ↔ False) ∧
      (MMLnonT.nElogicOR = MMLnonT.nDecl ↔ False) ∧ (MMLnonT.nElogicOR = MMLnonT.nDconstructor ↔ False) ∧
      (MMLnonT.nElogicOR = MMLnonT.nDType ↔ False) ∧ (MMLnonT.nElogicOR = MMLnonT.nConstructorName ↔ False) ∧
      (MMLnonT.nElogicOR = MMLnonT.nCompOps ↔ False) ∧ (MMLnonT.nElogicOR = MMLnonT.nAndFDecls ↔ False) ∧
      (MMLnonT.nElogicOR = MMLnonT.nAddOps ↔ False) ∧ (MMLnonT.nElogicAND = MMLnonT.nElogicOR ↔ False) ∧
      (MMLnonT.nEliteral = MMLnonT.nElogicOR ↔ False) ∧ (MMLnonT.nElistop = MMLnonT.nElogicOR ↔ False) ∧
      (MMLnonT.nElist2 = MMLnonT.nElogicOR ↔ False) ∧ (MMLnonT.nElist1 = MMLnonT.nElogicOR ↔ False) ∧
      (MMLnonT.nEhandle = MMLnonT.nElogicOR ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nElogicOR ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nElogicOR ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nElogicOR ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nElogicOR ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nElogicOR ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nElogicOR ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nElogicOR ↔ False) ∧
      (MMLnonT.nDtypeDecl = MMLnonT.nElogicOR ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nElogicOR ↔ False) ∧
      (MMLnonT.nDecls = MMLnonT.nElogicOR ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nElogicOR ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nElogicOR ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nElogicOR ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nElogicOR ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nElogicOR ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nElogicOR ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nElogicOR ↔ False) ∧
      (MMLnonT.nElogicAND = MMLnonT.nEliteral ↔ False) ∧ (MMLnonT.nElogicAND = MMLnonT.nElistop ↔ False) ∧
      (MMLnonT.nElogicAND = MMLnonT.nElist2 ↔ False) ∧ (MMLnonT.nElogicAND = MMLnonT.nElist1 ↔ False) ∧
      (MMLnonT.nElogicAND = MMLnonT.nEhandle ↔ False) ∧ (MMLnonT.nElogicAND = MMLnonT.nEcomp ↔ False) ∧
      tail101
    let tail99 : Prop :=
      (MMLnonT.nEmult = MMLnonT.nElogicOR ↔ False) ∧ (MMLnonT.nEmult = MMLnonT.nElogicAND ↔ False) ∧
      (MMLnonT.nEmult = MMLnonT.nEliteral ↔ False) ∧ (MMLnonT.nEmult = MMLnonT.nElistop ↔ False) ∧
      (MMLnonT.nEmult = MMLnonT.nElist2 ↔ False) ∧ (MMLnonT.nEmult = MMLnonT.nElist1 ↔ False) ∧
      (MMLnonT.nEmult = MMLnonT.nEhandle ↔ False) ∧ (MMLnonT.nEmult = MMLnonT.nEcomp ↔ False) ∧
      (MMLnonT.nEmult = MMLnonT.nEbefore ↔ False) ∧ (MMLnonT.nEmult = MMLnonT.nEbase ↔ False) ∧
      (MMLnonT.nEmult = MMLnonT.nEapp ↔ False) ∧ (MMLnonT.nEmult = MMLnonT.nEadd ↔ False) ∧
      (MMLnonT.nEmult = MMLnonT.nE ↔ False) ∧ (MMLnonT.nEmult = MMLnonT.nDtypeDecls ↔ False) ∧
      (MMLnonT.nEmult = MMLnonT.nDtypeDecl ↔ False) ∧ (MMLnonT.nEmult = MMLnonT.nDtypeCons ↔ False) ∧
      (MMLnonT.nEmult = MMLnonT.nDecls ↔ False) ∧ (MMLnonT.nEmult = MMLnonT.nDecl ↔ False) ∧
      (MMLnonT.nEmult = MMLnonT.nDconstructor ↔ False) ∧ (MMLnonT.nEmult = MMLnonT.nDType ↔ False) ∧
      (MMLnonT.nEmult = MMLnonT.nConstructorName ↔ False) ∧ (MMLnonT.nEmult = MMLnonT.nCompOps ↔ False) ∧
      (MMLnonT.nEmult = MMLnonT.nAndFDecls ↔ False) ∧ (MMLnonT.nEmult = MMLnonT.nAddOps ↔ False) ∧
      (MMLnonT.nElogicOR = MMLnonT.nEmult ↔ False) ∧ (MMLnonT.nElogicAND = MMLnonT.nEmult ↔ False) ∧
      (MMLnonT.nEliteral = MMLnonT.nEmult ↔ False) ∧ (MMLnonT.nElistop = MMLnonT.nEmult ↔ False) ∧
      (MMLnonT.nElist2 = MMLnonT.nEmult ↔ False) ∧ (MMLnonT.nElist1 = MMLnonT.nEmult ↔ False) ∧
      (MMLnonT.nEhandle = MMLnonT.nEmult ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nEmult ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nEmult ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nEmult ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nEmult ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nEmult ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nEmult ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nEmult ↔ False) ∧
      (MMLnonT.nDtypeDecl = MMLnonT.nEmult ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nEmult ↔ False) ∧
      (MMLnonT.nDecls = MMLnonT.nEmult ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nEmult ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nEmult ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nEmult ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nEmult ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nEmult ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nEmult ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nEmult ↔ False) ∧
      (MMLnonT.nElogicOR = MMLnonT.nElogicAND ↔ False) ∧ (MMLnonT.nElogicOR = MMLnonT.nEliteral ↔ False) ∧
      tail100
    let tail98 : Prop :=
      (MMLnonT.nErel = MMLnonT.nEmult ↔ False) ∧ (MMLnonT.nErel = MMLnonT.nElogicOR ↔ False) ∧
      (MMLnonT.nErel = MMLnonT.nElogicAND ↔ False) ∧ (MMLnonT.nErel = MMLnonT.nEliteral ↔ False) ∧
      (MMLnonT.nErel = MMLnonT.nElistop ↔ False) ∧ (MMLnonT.nErel = MMLnonT.nElist2 ↔ False) ∧
      (MMLnonT.nErel = MMLnonT.nElist1 ↔ False) ∧ (MMLnonT.nErel = MMLnonT.nEhandle ↔ False) ∧
      (MMLnonT.nErel = MMLnonT.nEcomp ↔ False) ∧ (MMLnonT.nErel = MMLnonT.nEbefore ↔ False) ∧
      (MMLnonT.nErel = MMLnonT.nEbase ↔ False) ∧ (MMLnonT.nErel = MMLnonT.nEapp ↔ False) ∧
      (MMLnonT.nErel = MMLnonT.nEadd ↔ False) ∧ (MMLnonT.nErel = MMLnonT.nE ↔ False) ∧
      (MMLnonT.nErel = MMLnonT.nDtypeDecls ↔ False) ∧ (MMLnonT.nErel = MMLnonT.nDtypeDecl ↔ False) ∧
      (MMLnonT.nErel = MMLnonT.nDtypeCons ↔ False) ∧ (MMLnonT.nErel = MMLnonT.nDecls ↔ False) ∧
      (MMLnonT.nErel = MMLnonT.nDecl ↔ False) ∧ (MMLnonT.nErel = MMLnonT.nDconstructor ↔ False) ∧
      (MMLnonT.nErel = MMLnonT.nDType ↔ False) ∧ (MMLnonT.nErel = MMLnonT.nConstructorName ↔ False) ∧
      (MMLnonT.nErel = MMLnonT.nCompOps ↔ False) ∧ (MMLnonT.nErel = MMLnonT.nAndFDecls ↔ False) ∧
      (MMLnonT.nErel = MMLnonT.nAddOps ↔ False) ∧ (MMLnonT.nEmult = MMLnonT.nErel ↔ False) ∧
      (MMLnonT.nElogicOR = MMLnonT.nErel ↔ False) ∧ (MMLnonT.nElogicAND = MMLnonT.nErel ↔ False) ∧
      (MMLnonT.nEliteral = MMLnonT.nErel ↔ False) ∧ (MMLnonT.nElistop = MMLnonT.nErel ↔ False) ∧
      (MMLnonT.nElist2 = MMLnonT.nErel ↔ False) ∧ (MMLnonT.nElist1 = MMLnonT.nErel ↔ False) ∧
      (MMLnonT.nEhandle = MMLnonT.nErel ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nErel ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nErel ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nErel ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nErel ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nErel ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nErel ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nErel ↔ False) ∧
      (MMLnonT.nDtypeDecl = MMLnonT.nErel ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nErel ↔ False) ∧
      (MMLnonT.nDecls = MMLnonT.nErel ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nErel ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nErel ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nErel ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nErel ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nErel ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nErel ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nErel ↔ False) ∧
      tail99
    let tail97 : Prop :=
      (MMLnonT.nEseq = MMLnonT.nElogicOR ↔ False) ∧ (MMLnonT.nEseq = MMLnonT.nElogicAND ↔ False) ∧
      (MMLnonT.nEseq = MMLnonT.nEliteral ↔ False) ∧ (MMLnonT.nEseq = MMLnonT.nElistop ↔ False) ∧
      (MMLnonT.nEseq = MMLnonT.nElist2 ↔ False) ∧ (MMLnonT.nEseq = MMLnonT.nElist1 ↔ False) ∧
      (MMLnonT.nEseq = MMLnonT.nEhandle ↔ False) ∧ (MMLnonT.nEseq = MMLnonT.nEcomp ↔ False) ∧
      (MMLnonT.nEseq = MMLnonT.nEbefore ↔ False) ∧ (MMLnonT.nEseq = MMLnonT.nEbase ↔ False) ∧
      (MMLnonT.nEseq = MMLnonT.nEapp ↔ False) ∧ (MMLnonT.nEseq = MMLnonT.nEadd ↔ False) ∧
      (MMLnonT.nEseq = MMLnonT.nE ↔ False) ∧ (MMLnonT.nEseq = MMLnonT.nDtypeDecls ↔ False) ∧
      (MMLnonT.nEseq = MMLnonT.nDtypeDecl ↔ False) ∧ (MMLnonT.nEseq = MMLnonT.nDtypeCons ↔ False) ∧
      (MMLnonT.nEseq = MMLnonT.nDecls ↔ False) ∧ (MMLnonT.nEseq = MMLnonT.nDecl ↔ False) ∧
      (MMLnonT.nEseq = MMLnonT.nDconstructor ↔ False) ∧ (MMLnonT.nEseq = MMLnonT.nDType ↔ False) ∧
      (MMLnonT.nEseq = MMLnonT.nConstructorName ↔ False) ∧ (MMLnonT.nEseq = MMLnonT.nCompOps ↔ False) ∧
      (MMLnonT.nEseq = MMLnonT.nAndFDecls ↔ False) ∧ (MMLnonT.nEseq = MMLnonT.nAddOps ↔ False) ∧
      (MMLnonT.nErel = MMLnonT.nEseq ↔ False) ∧ (MMLnonT.nEmult = MMLnonT.nEseq ↔ False) ∧
      (MMLnonT.nElogicOR = MMLnonT.nEseq ↔ False) ∧ (MMLnonT.nElogicAND = MMLnonT.nEseq ↔ False) ∧
      (MMLnonT.nEliteral = MMLnonT.nEseq ↔ False) ∧ (MMLnonT.nElistop = MMLnonT.nEseq ↔ False) ∧
      (MMLnonT.nElist2 = MMLnonT.nEseq ↔ False) ∧ (MMLnonT.nElist1 = MMLnonT.nEseq ↔ False) ∧
      (MMLnonT.nEhandle = MMLnonT.nEseq ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nEseq ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nEseq ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nEseq ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nEseq ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nEseq ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nEseq ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nEseq ↔ False) ∧
      (MMLnonT.nDtypeDecl = MMLnonT.nEseq ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nEseq ↔ False) ∧
      (MMLnonT.nDecls = MMLnonT.nEseq ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nEseq ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nEseq ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nEseq ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nEseq ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nEseq ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nEseq ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nEseq ↔ False) ∧
      tail98
    let tail96 : Prop :=
      (MMLnonT.nEtuple = MMLnonT.nElistop ↔ False) ∧ (MMLnonT.nEtuple = MMLnonT.nElist2 ↔ False) ∧
      (MMLnonT.nEtuple = MMLnonT.nElist1 ↔ False) ∧ (MMLnonT.nEtuple = MMLnonT.nEhandle ↔ False) ∧
      (MMLnonT.nEtuple = MMLnonT.nEcomp ↔ False) ∧ (MMLnonT.nEtuple = MMLnonT.nEbefore ↔ False) ∧
      (MMLnonT.nEtuple = MMLnonT.nEbase ↔ False) ∧ (MMLnonT.nEtuple = MMLnonT.nEapp ↔ False) ∧
      (MMLnonT.nEtuple = MMLnonT.nEadd ↔ False) ∧ (MMLnonT.nEtuple = MMLnonT.nE ↔ False) ∧
      (MMLnonT.nEtuple = MMLnonT.nDtypeDecls ↔ False) ∧ (MMLnonT.nEtuple = MMLnonT.nDtypeDecl ↔ False) ∧
      (MMLnonT.nEtuple = MMLnonT.nDtypeCons ↔ False) ∧ (MMLnonT.nEtuple = MMLnonT.nDecls ↔ False) ∧
      (MMLnonT.nEtuple = MMLnonT.nDecl ↔ False) ∧ (MMLnonT.nEtuple = MMLnonT.nDconstructor ↔ False) ∧
      (MMLnonT.nEtuple = MMLnonT.nDType ↔ False) ∧ (MMLnonT.nEtuple = MMLnonT.nConstructorName ↔ False) ∧
      (MMLnonT.nEtuple = MMLnonT.nCompOps ↔ False) ∧ (MMLnonT.nEtuple = MMLnonT.nAndFDecls ↔ False) ∧
      (MMLnonT.nEtuple = MMLnonT.nAddOps ↔ False) ∧ (MMLnonT.nEseq = MMLnonT.nEtuple ↔ False) ∧
      (MMLnonT.nErel = MMLnonT.nEtuple ↔ False) ∧ (MMLnonT.nEmult = MMLnonT.nEtuple ↔ False) ∧
      (MMLnonT.nElogicOR = MMLnonT.nEtuple ↔ False) ∧ (MMLnonT.nElogicAND = MMLnonT.nEtuple ↔ False) ∧
      (MMLnonT.nEliteral = MMLnonT.nEtuple ↔ False) ∧ (MMLnonT.nElistop = MMLnonT.nEtuple ↔ False) ∧
      (MMLnonT.nElist2 = MMLnonT.nEtuple ↔ False) ∧ (MMLnonT.nElist1 = MMLnonT.nEtuple ↔ False) ∧
      (MMLnonT.nEhandle = MMLnonT.nEtuple ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nEtuple ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nEtuple ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nEtuple ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nEtuple ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nEtuple ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nEtuple ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nEtuple ↔ False) ∧
      (MMLnonT.nDtypeDecl = MMLnonT.nEtuple ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nEtuple ↔ False) ∧
      (MMLnonT.nDecls = MMLnonT.nEtuple ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nEtuple ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nEtuple ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nEtuple ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nEtuple ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nEtuple ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nEtuple ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nEtuple ↔ False) ∧
      (MMLnonT.nEseq = MMLnonT.nErel ↔ False) ∧ (MMLnonT.nEseq = MMLnonT.nEmult ↔ False) ∧
      tail97
    let tail95 : Prop :=
      (MMLnonT.nEtyped = MMLnonT.nEbefore ↔ False) ∧ (MMLnonT.nEtyped = MMLnonT.nEbase ↔ False) ∧
      (MMLnonT.nEtyped = MMLnonT.nEapp ↔ False) ∧ (MMLnonT.nEtyped = MMLnonT.nEadd ↔ False) ∧
      (MMLnonT.nEtyped = MMLnonT.nE ↔ False) ∧ (MMLnonT.nEtyped = MMLnonT.nDtypeDecls ↔ False) ∧
      (MMLnonT.nEtyped = MMLnonT.nDtypeDecl ↔ False) ∧ (MMLnonT.nEtyped = MMLnonT.nDtypeCons ↔ False) ∧
      (MMLnonT.nEtyped = MMLnonT.nDecls ↔ False) ∧ (MMLnonT.nEtyped = MMLnonT.nDecl ↔ False) ∧
      (MMLnonT.nEtyped = MMLnonT.nDconstructor ↔ False) ∧ (MMLnonT.nEtyped = MMLnonT.nDType ↔ False) ∧
      (MMLnonT.nEtyped = MMLnonT.nConstructorName ↔ False) ∧ (MMLnonT.nEtyped = MMLnonT.nCompOps ↔ False) ∧
      (MMLnonT.nEtyped = MMLnonT.nAndFDecls ↔ False) ∧ (MMLnonT.nEtyped = MMLnonT.nAddOps ↔ False) ∧
      (MMLnonT.nEtuple = MMLnonT.nEtyped ↔ False) ∧ (MMLnonT.nEseq = MMLnonT.nEtyped ↔ False) ∧
      (MMLnonT.nErel = MMLnonT.nEtyped ↔ False) ∧ (MMLnonT.nEmult = MMLnonT.nEtyped ↔ False) ∧
      (MMLnonT.nElogicOR = MMLnonT.nEtyped ↔ False) ∧ (MMLnonT.nElogicAND = MMLnonT.nEtyped ↔ False) ∧
      (MMLnonT.nEliteral = MMLnonT.nEtyped ↔ False) ∧ (MMLnonT.nElistop = MMLnonT.nEtyped ↔ False) ∧
      (MMLnonT.nElist2 = MMLnonT.nEtyped ↔ False) ∧ (MMLnonT.nElist1 = MMLnonT.nEtyped ↔ False) ∧
      (MMLnonT.nEhandle = MMLnonT.nEtyped ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nEtyped ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nEtyped ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nEtyped ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nEtyped ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nEtyped ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nEtyped ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nEtyped ↔ False) ∧
      (MMLnonT.nDtypeDecl = MMLnonT.nEtyped ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nEtyped ↔ False) ∧
      (MMLnonT.nDecls = MMLnonT.nEtyped ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nEtyped ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nEtyped ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nEtyped ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nEtyped ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nEtyped ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nEtyped ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nEtyped ↔ False) ∧
      (MMLnonT.nEtuple = MMLnonT.nEseq ↔ False) ∧ (MMLnonT.nEtuple = MMLnonT.nErel ↔ False) ∧
      (MMLnonT.nEtuple = MMLnonT.nEmult ↔ False) ∧ (MMLnonT.nEtuple = MMLnonT.nElogicOR ↔ False) ∧
      (MMLnonT.nEtuple = MMLnonT.nElogicAND ↔ False) ∧ (MMLnonT.nEtuple = MMLnonT.nEliteral ↔ False) ∧
      tail96
    let tail94 : Prop :=
      (MMLnonT.nFDecl = MMLnonT.nDtypeCons ↔ False) ∧ (MMLnonT.nFDecl = MMLnonT.nDecls ↔ False) ∧
      (MMLnonT.nFDecl = MMLnonT.nDecl ↔ False) ∧ (MMLnonT.nFDecl = MMLnonT.nDconstructor ↔ False) ∧
      (MMLnonT.nFDecl = MMLnonT.nDType ↔ False) ∧ (MMLnonT.nFDecl = MMLnonT.nConstructorName ↔ False) ∧
      (MMLnonT.nFDecl = MMLnonT.nCompOps ↔ False) ∧ (MMLnonT.nFDecl = MMLnonT.nAndFDecls ↔ False) ∧
      (MMLnonT.nFDecl = MMLnonT.nAddOps ↔ False) ∧ (MMLnonT.nEtyped = MMLnonT.nFDecl ↔ False) ∧
      (MMLnonT.nEtuple = MMLnonT.nFDecl ↔ False) ∧ (MMLnonT.nEseq = MMLnonT.nFDecl ↔ False) ∧
      (MMLnonT.nErel = MMLnonT.nFDecl ↔ False) ∧ (MMLnonT.nEmult = MMLnonT.nFDecl ↔ False) ∧
      (MMLnonT.nElogicOR = MMLnonT.nFDecl ↔ False) ∧ (MMLnonT.nElogicAND = MMLnonT.nFDecl ↔ False) ∧
      (MMLnonT.nEliteral = MMLnonT.nFDecl ↔ False) ∧ (MMLnonT.nElistop = MMLnonT.nFDecl ↔ False) ∧
      (MMLnonT.nElist2 = MMLnonT.nFDecl ↔ False) ∧ (MMLnonT.nElist1 = MMLnonT.nFDecl ↔ False) ∧
      (MMLnonT.nEhandle = MMLnonT.nFDecl ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nFDecl ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nFDecl ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nFDecl ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nFDecl ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nFDecl ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nFDecl ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nFDecl ↔ False) ∧
      (MMLnonT.nDtypeDecl = MMLnonT.nFDecl ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nFDecl ↔ False) ∧
      (MMLnonT.nDecls = MMLnonT.nFDecl ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nFDecl ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nFDecl ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nFDecl ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nFDecl ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nFDecl ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nFDecl ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nFDecl ↔ False) ∧
      (MMLnonT.nEtyped = MMLnonT.nEtuple ↔ False) ∧ (MMLnonT.nEtyped = MMLnonT.nEseq ↔ False) ∧
      (MMLnonT.nEtyped = MMLnonT.nErel ↔ False) ∧ (MMLnonT.nEtyped = MMLnonT.nEmult ↔ False) ∧
      (MMLnonT.nEtyped = MMLnonT.nElogicOR ↔ False) ∧ (MMLnonT.nEtyped = MMLnonT.nElogicAND ↔ False) ∧
      (MMLnonT.nEtyped = MMLnonT.nEliteral ↔ False) ∧ (MMLnonT.nEtyped = MMLnonT.nElistop ↔ False) ∧
      (MMLnonT.nEtyped = MMLnonT.nElist2 ↔ False) ∧ (MMLnonT.nEtyped = MMLnonT.nElist1 ↔ False) ∧
      (MMLnonT.nEtyped = MMLnonT.nEhandle ↔ False) ∧ (MMLnonT.nEtyped = MMLnonT.nEcomp ↔ False) ∧
      tail95
    let tail93 : Prop :=
      (MMLnonT.nFDecl = MMLnonT.nFQV ↔ False) ∧ (MMLnonT.nEtyped = MMLnonT.nFQV ↔ False) ∧
      (MMLnonT.nEtuple = MMLnonT.nFQV ↔ False) ∧ (MMLnonT.nEseq = MMLnonT.nFQV ↔ False) ∧
      (MMLnonT.nErel = MMLnonT.nFQV ↔ False) ∧ (MMLnonT.nEmult = MMLnonT.nFQV ↔ False) ∧
      (MMLnonT.nElogicOR = MMLnonT.nFQV ↔ False) ∧ (MMLnonT.nElogicAND = MMLnonT.nFQV ↔ False) ∧
      (MMLnonT.nEliteral = MMLnonT.nFQV ↔ False) ∧ (MMLnonT.nElistop = MMLnonT.nFQV ↔ False) ∧
      (MMLnonT.nElist2 = MMLnonT.nFQV ↔ False) ∧ (MMLnonT.nElist1 = MMLnonT.nFQV ↔ False) ∧
      (MMLnonT.nEhandle = MMLnonT.nFQV ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nFQV ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nFQV ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nFQV ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nFQV ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nFQV ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nFQV ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nFQV ↔ False) ∧
      (MMLnonT.nDtypeDecl = MMLnonT.nFQV ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nFQV ↔ False) ∧
      (MMLnonT.nDecls = MMLnonT.nFQV ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nFQV ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nFQV ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nFQV ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nFQV ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nFQV ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nFQV ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nFQV ↔ False) ∧
      (MMLnonT.nFDecl = MMLnonT.nEtyped ↔ False) ∧ (MMLnonT.nFDecl = MMLnonT.nEtuple ↔ False) ∧
      (MMLnonT.nFDecl = MMLnonT.nEseq ↔ False) ∧ (MMLnonT.nFDecl = MMLnonT.nErel ↔ False) ∧
      (MMLnonT.nFDecl = MMLnonT.nEmult ↔ False) ∧ (MMLnonT.nFDecl = MMLnonT.nElogicOR ↔ False) ∧
      (MMLnonT.nFDecl = MMLnonT.nElogicAND ↔ False) ∧ (MMLnonT.nFDecl = MMLnonT.nEliteral ↔ False) ∧
      (MMLnonT.nFDecl = MMLnonT.nElistop ↔ False) ∧ (MMLnonT.nFDecl = MMLnonT.nElist2 ↔ False) ∧
      (MMLnonT.nFDecl = MMLnonT.nElist1 ↔ False) ∧ (MMLnonT.nFDecl = MMLnonT.nEhandle ↔ False) ∧
      (MMLnonT.nFDecl = MMLnonT.nEcomp ↔ False) ∧ (MMLnonT.nFDecl = MMLnonT.nEbefore ↔ False) ∧
      (MMLnonT.nFDecl = MMLnonT.nEbase ↔ False) ∧ (MMLnonT.nFDecl = MMLnonT.nEapp ↔ False) ∧
      (MMLnonT.nFDecl = MMLnonT.nEadd ↔ False) ∧ (MMLnonT.nFDecl = MMLnonT.nE ↔ False) ∧
      (MMLnonT.nFDecl = MMLnonT.nDtypeDecls ↔ False) ∧ (MMLnonT.nFDecl = MMLnonT.nDtypeDecl ↔ False) ∧
      tail94
    let tail92 : Prop :=
      (MMLnonT.nElist2 = MMLnonT.nLetDec ↔ False) ∧ (MMLnonT.nElist1 = MMLnonT.nLetDec ↔ False) ∧
      (MMLnonT.nEhandle = MMLnonT.nLetDec ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nLetDec ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nLetDec ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nLetDec ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nLetDec ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nLetDec ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nLetDec ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nLetDec ↔ False) ∧
      (MMLnonT.nDtypeDecl = MMLnonT.nLetDec ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nLetDec ↔ False) ∧
      (MMLnonT.nDecls = MMLnonT.nLetDec ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nLetDec ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nLetDec ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nLetDec ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nLetDec ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nLetDec ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nLetDec ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nLetDec ↔ False) ∧
      (MMLnonT.nFQV = MMLnonT.nFDecl ↔ False) ∧ (MMLnonT.nFQV = MMLnonT.nEtyped ↔ False) ∧
      (MMLnonT.nFQV = MMLnonT.nEtuple ↔ False) ∧ (MMLnonT.nFQV = MMLnonT.nEseq ↔ False) ∧
      (MMLnonT.nFQV = MMLnonT.nErel ↔ False) ∧ (MMLnonT.nFQV = MMLnonT.nEmult ↔ False) ∧
      (MMLnonT.nFQV = MMLnonT.nElogicOR ↔ False) ∧ (MMLnonT.nFQV = MMLnonT.nElogicAND ↔ False) ∧
      (MMLnonT.nFQV = MMLnonT.nEliteral ↔ False) ∧ (MMLnonT.nFQV = MMLnonT.nElistop ↔ False) ∧
      (MMLnonT.nFQV = MMLnonT.nElist2 ↔ False) ∧ (MMLnonT.nFQV = MMLnonT.nElist1 ↔ False) ∧
      (MMLnonT.nFQV = MMLnonT.nEhandle ↔ False) ∧ (MMLnonT.nFQV = MMLnonT.nEcomp ↔ False) ∧
      (MMLnonT.nFQV = MMLnonT.nEbefore ↔ False) ∧ (MMLnonT.nFQV = MMLnonT.nEbase ↔ False) ∧
      (MMLnonT.nFQV = MMLnonT.nEapp ↔ False) ∧ (MMLnonT.nFQV = MMLnonT.nEadd ↔ False) ∧
      (MMLnonT.nFQV = MMLnonT.nE ↔ False) ∧ (MMLnonT.nFQV = MMLnonT.nDtypeDecls ↔ False) ∧
      (MMLnonT.nFQV = MMLnonT.nDtypeDecl ↔ False) ∧ (MMLnonT.nFQV = MMLnonT.nDtypeCons ↔ False) ∧
      (MMLnonT.nFQV = MMLnonT.nDecls ↔ False) ∧ (MMLnonT.nFQV = MMLnonT.nDecl ↔ False) ∧
      (MMLnonT.nFQV = MMLnonT.nDconstructor ↔ False) ∧ (MMLnonT.nFQV = MMLnonT.nDType ↔ False) ∧
      (MMLnonT.nFQV = MMLnonT.nConstructorName ↔ False) ∧ (MMLnonT.nFQV = MMLnonT.nCompOps ↔ False) ∧
      (MMLnonT.nFQV = MMLnonT.nAndFDecls ↔ False) ∧ (MMLnonT.nFQV = MMLnonT.nAddOps ↔ False) ∧
      tail93
    let tail91 : Prop :=
      (MMLnonT.nDecls = MMLnonT.nLetDecs ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nLetDecs ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nLetDecs ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nLetDecs ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nLetDecs ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nLetDecs ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nLetDecs ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nLetDecs ↔ False) ∧
      (MMLnonT.nLetDec = MMLnonT.nFQV ↔ False) ∧ (MMLnonT.nLetDec = MMLnonT.nFDecl ↔ False) ∧
      (MMLnonT.nLetDec = MMLnonT.nEtyped ↔ False) ∧ (MMLnonT.nLetDec = MMLnonT.nEtuple ↔ False) ∧
      (MMLnonT.nLetDec = MMLnonT.nEseq ↔ False) ∧ (MMLnonT.nLetDec = MMLnonT.nErel ↔ False) ∧
      (MMLnonT.nLetDec = MMLnonT.nEmult ↔ False) ∧ (MMLnonT.nLetDec = MMLnonT.nElogicOR ↔ False) ∧
      (MMLnonT.nLetDec = MMLnonT.nElogicAND ↔ False) ∧ (MMLnonT.nLetDec = MMLnonT.nEliteral ↔ False) ∧
      (MMLnonT.nLetDec = MMLnonT.nElistop ↔ False) ∧ (MMLnonT.nLetDec = MMLnonT.nElist2 ↔ False) ∧
      (MMLnonT.nLetDec = MMLnonT.nElist1 ↔ False) ∧ (MMLnonT.nLetDec = MMLnonT.nEhandle ↔ False) ∧
      (MMLnonT.nLetDec = MMLnonT.nEcomp ↔ False) ∧ (MMLnonT.nLetDec = MMLnonT.nEbefore ↔ False) ∧
      (MMLnonT.nLetDec = MMLnonT.nEbase ↔ False) ∧ (MMLnonT.nLetDec = MMLnonT.nEapp ↔ False) ∧
      (MMLnonT.nLetDec = MMLnonT.nEadd ↔ False) ∧ (MMLnonT.nLetDec = MMLnonT.nE ↔ False) ∧
      (MMLnonT.nLetDec = MMLnonT.nDtypeDecls ↔ False) ∧ (MMLnonT.nLetDec = MMLnonT.nDtypeDecl ↔ False) ∧
      (MMLnonT.nLetDec = MMLnonT.nDtypeCons ↔ False) ∧ (MMLnonT.nLetDec = MMLnonT.nDecls ↔ False) ∧
      (MMLnonT.nLetDec = MMLnonT.nDecl ↔ False) ∧ (MMLnonT.nLetDec = MMLnonT.nDconstructor ↔ False) ∧
      (MMLnonT.nLetDec = MMLnonT.nDType ↔ False) ∧ (MMLnonT.nLetDec = MMLnonT.nConstructorName ↔ False) ∧
      (MMLnonT.nLetDec = MMLnonT.nCompOps ↔ False) ∧ (MMLnonT.nLetDec = MMLnonT.nAndFDecls ↔ False) ∧
      (MMLnonT.nLetDec = MMLnonT.nAddOps ↔ False) ∧ (MMLnonT.nFQV = MMLnonT.nLetDec ↔ False) ∧
      (MMLnonT.nFDecl = MMLnonT.nLetDec ↔ False) ∧ (MMLnonT.nEtyped = MMLnonT.nLetDec ↔ False) ∧
      (MMLnonT.nEtuple = MMLnonT.nLetDec ↔ False) ∧ (MMLnonT.nEseq = MMLnonT.nLetDec ↔ False) ∧
      (MMLnonT.nErel = MMLnonT.nLetDec ↔ False) ∧ (MMLnonT.nEmult = MMLnonT.nLetDec ↔ False) ∧
      (MMLnonT.nElogicOR = MMLnonT.nLetDec ↔ False) ∧ (MMLnonT.nElogicAND = MMLnonT.nLetDec ↔ False) ∧
      (MMLnonT.nEliteral = MMLnonT.nLetDec ↔ False) ∧ (MMLnonT.nElistop = MMLnonT.nLetDec ↔ False) ∧
      tail92
    let tail90 : Prop :=
      (MMLnonT.nLetDecs = MMLnonT.nErel ↔ False) ∧ (MMLnonT.nLetDecs = MMLnonT.nEmult ↔ False) ∧
      (MMLnonT.nLetDecs = MMLnonT.nElogicOR ↔ False) ∧ (MMLnonT.nLetDecs = MMLnonT.nElogicAND ↔ False) ∧
      (MMLnonT.nLetDecs = MMLnonT.nEliteral ↔ False) ∧ (MMLnonT.nLetDecs = MMLnonT.nElistop ↔ False) ∧
      (MMLnonT.nLetDecs = MMLnonT.nElist2 ↔ False) ∧ (MMLnonT.nLetDecs = MMLnonT.nElist1 ↔ False) ∧
      (MMLnonT.nLetDecs = MMLnonT.nEhandle ↔ False) ∧ (MMLnonT.nLetDecs = MMLnonT.nEcomp ↔ False) ∧
      (MMLnonT.nLetDecs = MMLnonT.nEbefore ↔ False) ∧ (MMLnonT.nLetDecs = MMLnonT.nEbase ↔ False) ∧
      (MMLnonT.nLetDecs = MMLnonT.nEapp ↔ False) ∧ (MMLnonT.nLetDecs = MMLnonT.nEadd ↔ False) ∧
      (MMLnonT.nLetDecs = MMLnonT.nE ↔ False) ∧ (MMLnonT.nLetDecs = MMLnonT.nDtypeDecls ↔ False) ∧
      (MMLnonT.nLetDecs = MMLnonT.nDtypeDecl ↔ False) ∧ (MMLnonT.nLetDecs = MMLnonT.nDtypeCons ↔ False) ∧
      (MMLnonT.nLetDecs = MMLnonT.nDecls ↔ False) ∧ (MMLnonT.nLetDecs = MMLnonT.nDecl ↔ False) ∧
      (MMLnonT.nLetDecs = MMLnonT.nDconstructor ↔ False) ∧ (MMLnonT.nLetDecs = MMLnonT.nDType ↔ False) ∧
      (MMLnonT.nLetDecs = MMLnonT.nConstructorName ↔ False) ∧ (MMLnonT.nLetDecs = MMLnonT.nCompOps ↔ False) ∧
      (MMLnonT.nLetDecs = MMLnonT.nAndFDecls ↔ False) ∧ (MMLnonT.nLetDecs = MMLnonT.nAddOps ↔ False) ∧
      (MMLnonT.nLetDec = MMLnonT.nLetDecs ↔ False) ∧ (MMLnonT.nFQV = MMLnonT.nLetDecs ↔ False) ∧
      (MMLnonT.nFDecl = MMLnonT.nLetDecs ↔ False) ∧ (MMLnonT.nEtyped = MMLnonT.nLetDecs ↔ False) ∧
      (MMLnonT.nEtuple = MMLnonT.nLetDecs ↔ False) ∧ (MMLnonT.nEseq = MMLnonT.nLetDecs ↔ False) ∧
      (MMLnonT.nErel = MMLnonT.nLetDecs ↔ False) ∧ (MMLnonT.nEmult = MMLnonT.nLetDecs ↔ False) ∧
      (MMLnonT.nElogicOR = MMLnonT.nLetDecs ↔ False) ∧ (MMLnonT.nElogicAND = MMLnonT.nLetDecs ↔ False) ∧
      (MMLnonT.nEliteral = MMLnonT.nLetDecs ↔ False) ∧ (MMLnonT.nElistop = MMLnonT.nLetDecs ↔ False) ∧
      (MMLnonT.nElist2 = MMLnonT.nLetDecs ↔ False) ∧ (MMLnonT.nElist1 = MMLnonT.nLetDecs ↔ False) ∧
      (MMLnonT.nEhandle = MMLnonT.nLetDecs ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nLetDecs ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nLetDecs ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nLetDecs ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nLetDecs ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nLetDecs ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nLetDecs ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nLetDecs ↔ False) ∧
      (MMLnonT.nDtypeDecl = MMLnonT.nLetDecs ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nLetDecs ↔ False) ∧
      tail91
    let tail89 : Prop :=
      (MMLnonT.nListOps = MMLnonT.nDtypeDecls ↔ False) ∧ (MMLnonT.nListOps = MMLnonT.nDtypeDecl ↔ False) ∧
      (MMLnonT.nListOps = MMLnonT.nDtypeCons ↔ False) ∧ (MMLnonT.nListOps = MMLnonT.nDecls ↔ False) ∧
      (MMLnonT.nListOps = MMLnonT.nDecl ↔ False) ∧ (MMLnonT.nListOps = MMLnonT.nDconstructor ↔ False) ∧
      (MMLnonT.nListOps = MMLnonT.nDType ↔ False) ∧ (MMLnonT.nListOps = MMLnonT.nConstructorName ↔ False) ∧
      (MMLnonT.nListOps = MMLnonT.nCompOps ↔ False) ∧ (MMLnonT.nListOps = MMLnonT.nAndFDecls ↔ False) ∧
      (MMLnonT.nListOps = MMLnonT.nAddOps ↔ False) ∧ (MMLnonT.nLetDecs = MMLnonT.nListOps ↔ False) ∧
      (MMLnonT.nLetDec = MMLnonT.nListOps ↔ False) ∧ (MMLnonT.nFQV = MMLnonT.nListOps ↔ False) ∧
      (MMLnonT.nFDecl = MMLnonT.nListOps ↔ False) ∧ (MMLnonT.nEtyped = MMLnonT.nListOps ↔ False) ∧
      (MMLnonT.nEtuple = MMLnonT.nListOps ↔ False) ∧ (MMLnonT.nEseq = MMLnonT.nListOps ↔ False) ∧
      (MMLnonT.nErel = MMLnonT.nListOps ↔ False) ∧ (MMLnonT.nEmult = MMLnonT.nListOps ↔ False) ∧
      (MMLnonT.nElogicOR = MMLnonT.nListOps ↔ False) ∧ (MMLnonT.nElogicAND = MMLnonT.nListOps ↔ False) ∧
      (MMLnonT.nEliteral = MMLnonT.nListOps ↔ False) ∧ (MMLnonT.nElistop = MMLnonT.nListOps ↔ False) ∧
      (MMLnonT.nElist2 = MMLnonT.nListOps ↔ False) ∧ (MMLnonT.nElist1 = MMLnonT.nListOps ↔ False) ∧
      (MMLnonT.nEhandle = MMLnonT.nListOps ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nListOps ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nListOps ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nListOps ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nListOps ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nListOps ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nListOps ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nListOps ↔ False) ∧
      (MMLnonT.nDtypeDecl = MMLnonT.nListOps ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nListOps ↔ False) ∧
      (MMLnonT.nDecls = MMLnonT.nListOps ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nListOps ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nListOps ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nListOps ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nListOps ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nListOps ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nListOps ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nListOps ↔ False) ∧
      (MMLnonT.nLetDecs = MMLnonT.nLetDec ↔ False) ∧ (MMLnonT.nLetDecs = MMLnonT.nFQV ↔ False) ∧
      (MMLnonT.nLetDecs = MMLnonT.nFDecl ↔ False) ∧ (MMLnonT.nLetDecs = MMLnonT.nEtyped ↔ False) ∧
      (MMLnonT.nLetDecs = MMLnonT.nEtuple ↔ False) ∧ (MMLnonT.nLetDecs = MMLnonT.nEseq ↔ False) ∧
      tail90
    let tail88 : Prop :=
      (MMLnonT.nEtuple = MMLnonT.nModPath ↔ False) ∧ (MMLnonT.nEseq = MMLnonT.nModPath ↔ False) ∧
      (MMLnonT.nErel = MMLnonT.nModPath ↔ False) ∧ (MMLnonT.nEmult = MMLnonT.nModPath ↔ False) ∧
      (MMLnonT.nElogicOR = MMLnonT.nModPath ↔ False) ∧ (MMLnonT.nElogicAND = MMLnonT.nModPath ↔ False) ∧
      (MMLnonT.nEliteral = MMLnonT.nModPath ↔ False) ∧ (MMLnonT.nElistop = MMLnonT.nModPath ↔ False) ∧
      (MMLnonT.nElist2 = MMLnonT.nModPath ↔ False) ∧ (MMLnonT.nElist1 = MMLnonT.nModPath ↔ False) ∧
      (MMLnonT.nEhandle = MMLnonT.nModPath ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nModPath ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nModPath ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nModPath ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nModPath ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nModPath ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nModPath ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nModPath ↔ False) ∧
      (MMLnonT.nDtypeDecl = MMLnonT.nModPath ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nModPath ↔ False) ∧
      (MMLnonT.nDecls = MMLnonT.nModPath ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nModPath ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nModPath ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nModPath ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nModPath ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nModPath ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nModPath ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nModPath ↔ False) ∧
      (MMLnonT.nListOps = MMLnonT.nLetDecs ↔ False) ∧ (MMLnonT.nListOps = MMLnonT.nLetDec ↔ False) ∧
      (MMLnonT.nListOps = MMLnonT.nFQV ↔ False) ∧ (MMLnonT.nListOps = MMLnonT.nFDecl ↔ False) ∧
      (MMLnonT.nListOps = MMLnonT.nEtyped ↔ False) ∧ (MMLnonT.nListOps = MMLnonT.nEtuple ↔ False) ∧
      (MMLnonT.nListOps = MMLnonT.nEseq ↔ False) ∧ (MMLnonT.nListOps = MMLnonT.nErel ↔ False) ∧
      (MMLnonT.nListOps = MMLnonT.nEmult ↔ False) ∧ (MMLnonT.nListOps = MMLnonT.nElogicOR ↔ False) ∧
      (MMLnonT.nListOps = MMLnonT.nElogicAND ↔ False) ∧ (MMLnonT.nListOps = MMLnonT.nEliteral ↔ False) ∧
      (MMLnonT.nListOps = MMLnonT.nElistop ↔ False) ∧ (MMLnonT.nListOps = MMLnonT.nElist2 ↔ False) ∧
      (MMLnonT.nListOps = MMLnonT.nElist1 ↔ False) ∧ (MMLnonT.nListOps = MMLnonT.nEhandle ↔ False) ∧
      (MMLnonT.nListOps = MMLnonT.nEcomp ↔ False) ∧ (MMLnonT.nListOps = MMLnonT.nEbefore ↔ False) ∧
      (MMLnonT.nListOps = MMLnonT.nEbase ↔ False) ∧ (MMLnonT.nListOps = MMLnonT.nEapp ↔ False) ∧
      (MMLnonT.nListOps = MMLnonT.nEadd ↔ False) ∧ (MMLnonT.nListOps = MMLnonT.nE ↔ False) ∧
      tail89
    let tail87 : Prop :=
      (MMLnonT.nDtypeDecl = MMLnonT.nMultOps ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nMultOps ↔ False) ∧
      (MMLnonT.nDecls = MMLnonT.nMultOps ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nMultOps ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nMultOps ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nMultOps ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nMultOps ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nMultOps ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nMultOps ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nMultOps ↔ False) ∧
      (MMLnonT.nModPath = MMLnonT.nListOps ↔ False) ∧ (MMLnonT.nModPath = MMLnonT.nLetDecs ↔ False) ∧
      (MMLnonT.nModPath = MMLnonT.nLetDec ↔ False) ∧ (MMLnonT.nModPath = MMLnonT.nFQV ↔ False) ∧
      (MMLnonT.nModPath = MMLnonT.nFDecl ↔ False) ∧ (MMLnonT.nModPath = MMLnonT.nEtyped ↔ False) ∧
      (MMLnonT.nModPath = MMLnonT.nEtuple ↔ False) ∧ (MMLnonT.nModPath = MMLnonT.nEseq ↔ False) ∧
      (MMLnonT.nModPath = MMLnonT.nErel ↔ False) ∧ (MMLnonT.nModPath = MMLnonT.nEmult ↔ False) ∧
      (MMLnonT.nModPath = MMLnonT.nElogicOR ↔ False) ∧ (MMLnonT.nModPath = MMLnonT.nElogicAND ↔ False) ∧
      (MMLnonT.nModPath = MMLnonT.nEliteral ↔ False) ∧ (MMLnonT.nModPath = MMLnonT.nElistop ↔ False) ∧
      (MMLnonT.nModPath = MMLnonT.nElist2 ↔ False) ∧ (MMLnonT.nModPath = MMLnonT.nElist1 ↔ False) ∧
      (MMLnonT.nModPath = MMLnonT.nEhandle ↔ False) ∧ (MMLnonT.nModPath = MMLnonT.nEcomp ↔ False) ∧
      (MMLnonT.nModPath = MMLnonT.nEbefore ↔ False) ∧ (MMLnonT.nModPath = MMLnonT.nEbase ↔ False) ∧
      (MMLnonT.nModPath = MMLnonT.nEapp ↔ False) ∧ (MMLnonT.nModPath = MMLnonT.nEadd ↔ False) ∧
      (MMLnonT.nModPath = MMLnonT.nE ↔ False) ∧ (MMLnonT.nModPath = MMLnonT.nDtypeDecls ↔ False) ∧
      (MMLnonT.nModPath = MMLnonT.nDtypeDecl ↔ False) ∧ (MMLnonT.nModPath = MMLnonT.nDtypeCons ↔ False) ∧
      (MMLnonT.nModPath = MMLnonT.nDecls ↔ False) ∧ (MMLnonT.nModPath = MMLnonT.nDecl ↔ False) ∧
      (MMLnonT.nModPath = MMLnonT.nDconstructor ↔ False) ∧ (MMLnonT.nModPath = MMLnonT.nDType ↔ False) ∧
      (MMLnonT.nModPath = MMLnonT.nConstructorName ↔ False) ∧ (MMLnonT.nModPath = MMLnonT.nCompOps ↔ False) ∧
      (MMLnonT.nModPath = MMLnonT.nAndFDecls ↔ False) ∧ (MMLnonT.nModPath = MMLnonT.nAddOps ↔ False) ∧
      (MMLnonT.nListOps = MMLnonT.nModPath ↔ False) ∧ (MMLnonT.nLetDecs = MMLnonT.nModPath ↔ False) ∧
      (MMLnonT.nLetDec = MMLnonT.nModPath ↔ False) ∧ (MMLnonT.nFQV = MMLnonT.nModPath ↔ False) ∧
      (MMLnonT.nFDecl = MMLnonT.nModPath ↔ False) ∧ (MMLnonT.nEtyped = MMLnonT.nModPath ↔ False) ∧
      tail88
    let tail86 : Prop :=
      (MMLnonT.nMultOps = MMLnonT.nEmult ↔ False) ∧ (MMLnonT.nMultOps = MMLnonT.nElogicOR ↔ False) ∧
      (MMLnonT.nMultOps = MMLnonT.nElogicAND ↔ False) ∧ (MMLnonT.nMultOps = MMLnonT.nEliteral ↔ False) ∧
      (MMLnonT.nMultOps = MMLnonT.nElistop ↔ False) ∧ (MMLnonT.nMultOps = MMLnonT.nElist2 ↔ False) ∧
      (MMLnonT.nMultOps = MMLnonT.nElist1 ↔ False) ∧ (MMLnonT.nMultOps = MMLnonT.nEhandle ↔ False) ∧
      (MMLnonT.nMultOps = MMLnonT.nEcomp ↔ False) ∧ (MMLnonT.nMultOps = MMLnonT.nEbefore ↔ False) ∧
      (MMLnonT.nMultOps = MMLnonT.nEbase ↔ False) ∧ (MMLnonT.nMultOps = MMLnonT.nEapp ↔ False) ∧
      (MMLnonT.nMultOps = MMLnonT.nEadd ↔ False) ∧ (MMLnonT.nMultOps = MMLnonT.nE ↔ False) ∧
      (MMLnonT.nMultOps = MMLnonT.nDtypeDecls ↔ False) ∧ (MMLnonT.nMultOps = MMLnonT.nDtypeDecl ↔ False) ∧
      (MMLnonT.nMultOps = MMLnonT.nDtypeCons ↔ False) ∧ (MMLnonT.nMultOps = MMLnonT.nDecls ↔ False) ∧
      (MMLnonT.nMultOps = MMLnonT.nDecl ↔ False) ∧ (MMLnonT.nMultOps = MMLnonT.nDconstructor ↔ False) ∧
      (MMLnonT.nMultOps = MMLnonT.nDType ↔ False) ∧ (MMLnonT.nMultOps = MMLnonT.nConstructorName ↔ False) ∧
      (MMLnonT.nMultOps = MMLnonT.nCompOps ↔ False) ∧ (MMLnonT.nMultOps = MMLnonT.nAndFDecls ↔ False) ∧
      (MMLnonT.nMultOps = MMLnonT.nAddOps ↔ False) ∧ (MMLnonT.nModPath = MMLnonT.nMultOps ↔ False) ∧
      (MMLnonT.nListOps = MMLnonT.nMultOps ↔ False) ∧ (MMLnonT.nLetDecs = MMLnonT.nMultOps ↔ False) ∧
      (MMLnonT.nLetDec = MMLnonT.nMultOps ↔ False) ∧ (MMLnonT.nFQV = MMLnonT.nMultOps ↔ False) ∧
      (MMLnonT.nFDecl = MMLnonT.nMultOps ↔ False) ∧ (MMLnonT.nEtyped = MMLnonT.nMultOps ↔ False) ∧
      (MMLnonT.nEtuple = MMLnonT.nMultOps ↔ False) ∧ (MMLnonT.nEseq = MMLnonT.nMultOps ↔ False) ∧
      (MMLnonT.nErel = MMLnonT.nMultOps ↔ False) ∧ (MMLnonT.nEmult = MMLnonT.nMultOps ↔ False) ∧
      (MMLnonT.nElogicOR = MMLnonT.nMultOps ↔ False) ∧ (MMLnonT.nElogicAND = MMLnonT.nMultOps ↔ False) ∧
      (MMLnonT.nEliteral = MMLnonT.nMultOps ↔ False) ∧ (MMLnonT.nElistop = MMLnonT.nMultOps ↔ False) ∧
      (MMLnonT.nElist2 = MMLnonT.nMultOps ↔ False) ∧ (MMLnonT.nElist1 = MMLnonT.nMultOps ↔ False) ∧
      (MMLnonT.nEhandle = MMLnonT.nMultOps ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nMultOps ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nMultOps ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nMultOps ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nMultOps ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nMultOps ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nMultOps ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nMultOps ↔ False) ∧
      tail87
    let tail85 : Prop :=
      (MMLnonT.nNonETopLevelDecs = MMLnonT.nConstructorName ↔ False) ∧ (MMLnonT.nNonETopLevelDecs = MMLnonT.nCompOps ↔ False) ∧
      (MMLnonT.nNonETopLevelDecs = MMLnonT.nAndFDecls ↔ False) ∧ (MMLnonT.nNonETopLevelDecs = MMLnonT.nAddOps ↔ False) ∧
      (MMLnonT.nMultOps = MMLnonT.nNonETopLevelDecs ↔ False) ∧ (MMLnonT.nModPath = MMLnonT.nNonETopLevelDecs ↔ False) ∧
      (MMLnonT.nListOps = MMLnonT.nNonETopLevelDecs ↔ False) ∧ (MMLnonT.nLetDecs = MMLnonT.nNonETopLevelDecs ↔ False) ∧
      (MMLnonT.nLetDec = MMLnonT.nNonETopLevelDecs ↔ False) ∧ (MMLnonT.nFQV = MMLnonT.nNonETopLevelDecs ↔ False) ∧
      (MMLnonT.nFDecl = MMLnonT.nNonETopLevelDecs ↔ False) ∧ (MMLnonT.nEtyped = MMLnonT.nNonETopLevelDecs ↔ False) ∧
      (MMLnonT.nEtuple = MMLnonT.nNonETopLevelDecs ↔ False) ∧ (MMLnonT.nEseq = MMLnonT.nNonETopLevelDecs ↔ False) ∧
      (MMLnonT.nErel = MMLnonT.nNonETopLevelDecs ↔ False) ∧ (MMLnonT.nEmult = MMLnonT.nNonETopLevelDecs ↔ False) ∧
      (MMLnonT.nElogicOR = MMLnonT.nNonETopLevelDecs ↔ False) ∧ (MMLnonT.nElogicAND = MMLnonT.nNonETopLevelDecs ↔ False) ∧
      (MMLnonT.nEliteral = MMLnonT.nNonETopLevelDecs ↔ False) ∧ (MMLnonT.nElistop = MMLnonT.nNonETopLevelDecs ↔ False) ∧
      (MMLnonT.nElist2 = MMLnonT.nNonETopLevelDecs ↔ False) ∧ (MMLnonT.nElist1 = MMLnonT.nNonETopLevelDecs ↔ False) ∧
      (MMLnonT.nEhandle = MMLnonT.nNonETopLevelDecs ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nNonETopLevelDecs ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nNonETopLevelDecs ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nNonETopLevelDecs ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nNonETopLevelDecs ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nNonETopLevelDecs ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nNonETopLevelDecs ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nNonETopLevelDecs ↔ False) ∧
      (MMLnonT.nDtypeDecl = MMLnonT.nNonETopLevelDecs ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nNonETopLevelDecs ↔ False) ∧
      (MMLnonT.nDecls = MMLnonT.nNonETopLevelDecs ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nNonETopLevelDecs ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nNonETopLevelDecs ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nNonETopLevelDecs ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nNonETopLevelDecs ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nNonETopLevelDecs ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nNonETopLevelDecs ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nNonETopLevelDecs ↔ False) ∧
      (MMLnonT.nMultOps = MMLnonT.nModPath ↔ False) ∧ (MMLnonT.nMultOps = MMLnonT.nListOps ↔ False) ∧
      (MMLnonT.nMultOps = MMLnonT.nLetDecs ↔ False) ∧ (MMLnonT.nMultOps = MMLnonT.nLetDec ↔ False) ∧
      (MMLnonT.nMultOps = MMLnonT.nFQV ↔ False) ∧ (MMLnonT.nMultOps = MMLnonT.nFDecl ↔ False) ∧
      (MMLnonT.nMultOps = MMLnonT.nEtyped ↔ False) ∧ (MMLnonT.nMultOps = MMLnonT.nEtuple ↔ False) ∧
      (MMLnonT.nMultOps = MMLnonT.nEseq ↔ False) ∧ (MMLnonT.nMultOps = MMLnonT.nErel ↔ False) ∧
      tail86
    let tail84 : Prop :=
      (MMLnonT.nEhandle = MMLnonT.nOpID ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nOpID ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nOpID ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nOpID ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nOpID ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nOpID ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nOpID ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nOpID ↔ False) ∧
      (MMLnonT.nDtypeDecl = MMLnonT.nOpID ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nOpID ↔ False) ∧
      (MMLnonT.nDecls = MMLnonT.nOpID ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nOpID ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nOpID ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nOpID ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nOpID ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nOpID ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nOpID ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nOpID ↔ False) ∧
      (MMLnonT.nNonETopLevelDecs = MMLnonT.nMultOps ↔ False) ∧ (MMLnonT.nNonETopLevelDecs = MMLnonT.nModPath ↔ False) ∧
      (MMLnonT.nNonETopLevelDecs = MMLnonT.nListOps ↔ False) ∧ (MMLnonT.nNonETopLevelDecs = MMLnonT.nLetDecs ↔ False) ∧
      (MMLnonT.nNonETopLevelDecs = MMLnonT.nLetDec ↔ False) ∧ (MMLnonT.nNonETopLevelDecs = MMLnonT.nFQV ↔ False) ∧
      (MMLnonT.nNonETopLevelDecs = MMLnonT.nFDecl ↔ False) ∧ (MMLnonT.nNonETopLevelDecs = MMLnonT.nEtyped ↔ False) ∧
      (MMLnonT.nNonETopLevelDecs = MMLnonT.nEtuple ↔ False) ∧ (MMLnonT.nNonETopLevelDecs = MMLnonT.nEseq ↔ False) ∧
      (MMLnonT.nNonETopLevelDecs = MMLnonT.nErel ↔ False) ∧ (MMLnonT.nNonETopLevelDecs = MMLnonT.nEmult ↔ False) ∧
      (MMLnonT.nNonETopLevelDecs = MMLnonT.nElogicOR ↔ False) ∧ (MMLnonT.nNonETopLevelDecs = MMLnonT.nElogicAND ↔ False) ∧
      (MMLnonT.nNonETopLevelDecs = MMLnonT.nEliteral ↔ False) ∧ (MMLnonT.nNonETopLevelDecs = MMLnonT.nElistop ↔ False) ∧
      (MMLnonT.nNonETopLevelDecs = MMLnonT.nElist2 ↔ False) ∧ (MMLnonT.nNonETopLevelDecs = MMLnonT.nElist1 ↔ False) ∧
      (MMLnonT.nNonETopLevelDecs = MMLnonT.nEhandle ↔ False) ∧ (MMLnonT.nNonETopLevelDecs = MMLnonT.nEcomp ↔ False) ∧
      (MMLnonT.nNonETopLevelDecs = MMLnonT.nEbefore ↔ False) ∧ (MMLnonT.nNonETopLevelDecs = MMLnonT.nEbase ↔ False) ∧
      (MMLnonT.nNonETopLevelDecs = MMLnonT.nEapp ↔ False) ∧ (MMLnonT.nNonETopLevelDecs = MMLnonT.nEadd ↔ False) ∧
      (MMLnonT.nNonETopLevelDecs = MMLnonT.nE ↔ False) ∧ (MMLnonT.nNonETopLevelDecs = MMLnonT.nDtypeDecls ↔ False) ∧
      (MMLnonT.nNonETopLevelDecs = MMLnonT.nDtypeDecl ↔ False) ∧ (MMLnonT.nNonETopLevelDecs = MMLnonT.nDtypeCons ↔ False) ∧
      (MMLnonT.nNonETopLevelDecs = MMLnonT.nDecls ↔ False) ∧ (MMLnonT.nNonETopLevelDecs = MMLnonT.nDecl ↔ False) ∧
      (MMLnonT.nNonETopLevelDecs = MMLnonT.nDconstructor ↔ False) ∧ (MMLnonT.nNonETopLevelDecs = MMLnonT.nDType ↔ False) ∧
      tail85
    let tail83 : Prop :=
      (MMLnonT.nOpID = MMLnonT.nFQV ↔ False) ∧ (MMLnonT.nOpID = MMLnonT.nFDecl ↔ False) ∧
      (MMLnonT.nOpID = MMLnonT.nEtyped ↔ False) ∧ (MMLnonT.nOpID = MMLnonT.nEtuple ↔ False) ∧
      (MMLnonT.nOpID = MMLnonT.nEseq ↔ False) ∧ (MMLnonT.nOpID = MMLnonT.nErel ↔ False) ∧
      (MMLnonT.nOpID = MMLnonT.nEmult ↔ False) ∧ (MMLnonT.nOpID = MMLnonT.nElogicOR ↔ False) ∧
      (MMLnonT.nOpID = MMLnonT.nElogicAND ↔ False) ∧ (MMLnonT.nOpID = MMLnonT.nEliteral ↔ False) ∧
      (MMLnonT.nOpID = MMLnonT.nElistop ↔ False) ∧ (MMLnonT.nOpID = MMLnonT.nElist2 ↔ False) ∧
      (MMLnonT.nOpID = MMLnonT.nElist1 ↔ False) ∧ (MMLnonT.nOpID = MMLnonT.nEhandle ↔ False) ∧
      (MMLnonT.nOpID = MMLnonT.nEcomp ↔ False) ∧ (MMLnonT.nOpID = MMLnonT.nEbefore ↔ False) ∧
      (MMLnonT.nOpID = MMLnonT.nEbase ↔ False) ∧ (MMLnonT.nOpID = MMLnonT.nEapp ↔ False) ∧
      (MMLnonT.nOpID = MMLnonT.nEadd ↔ False) ∧ (MMLnonT.nOpID = MMLnonT.nE ↔ False) ∧
      (MMLnonT.nOpID = MMLnonT.nDtypeDecls ↔ False) ∧ (MMLnonT.nOpID = MMLnonT.nDtypeDecl ↔ False) ∧
      (MMLnonT.nOpID = MMLnonT.nDtypeCons ↔ False) ∧ (MMLnonT.nOpID = MMLnonT.nDecls ↔ False) ∧
      (MMLnonT.nOpID = MMLnonT.nDecl ↔ False) ∧ (MMLnonT.nOpID = MMLnonT.nDconstructor ↔ False) ∧
      (MMLnonT.nOpID = MMLnonT.nDType ↔ False) ∧ (MMLnonT.nOpID = MMLnonT.nConstructorName ↔ False) ∧
      (MMLnonT.nOpID = MMLnonT.nCompOps ↔ False) ∧ (MMLnonT.nOpID = MMLnonT.nAndFDecls ↔ False) ∧
      (MMLnonT.nOpID = MMLnonT.nAddOps ↔ False) ∧ (MMLnonT.nNonETopLevelDecs = MMLnonT.nOpID ↔ False) ∧
      (MMLnonT.nMultOps = MMLnonT.nOpID ↔ False) ∧ (MMLnonT.nModPath = MMLnonT.nOpID ↔ False) ∧
      (MMLnonT.nListOps = MMLnonT.nOpID ↔ False) ∧ (MMLnonT.nLetDecs = MMLnonT.nOpID ↔ False) ∧
      (MMLnonT.nLetDec = MMLnonT.nOpID ↔ False) ∧ (MMLnonT.nFQV = MMLnonT.nOpID ↔ False) ∧
      (MMLnonT.nFDecl = MMLnonT.nOpID ↔ False) ∧ (MMLnonT.nEtyped = MMLnonT.nOpID ↔ False) ∧
      (MMLnonT.nEtuple = MMLnonT.nOpID ↔ False) ∧ (MMLnonT.nEseq = MMLnonT.nOpID ↔ False) ∧
      (MMLnonT.nErel = MMLnonT.nOpID ↔ False) ∧ (MMLnonT.nEmult = MMLnonT.nOpID ↔ False) ∧
      (MMLnonT.nElogicOR = MMLnonT.nOpID ↔ False) ∧ (MMLnonT.nElogicAND = MMLnonT.nOpID ↔ False) ∧
      (MMLnonT.nEliteral = MMLnonT.nOpID ↔ False) ∧ (MMLnonT.nElistop = MMLnonT.nOpID ↔ False) ∧
      (MMLnonT.nElist2 = MMLnonT.nOpID ↔ False) ∧ (MMLnonT.nElist1 = MMLnonT.nOpID ↔ False) ∧
      tail84
    let tail82 : Prop :=
      (MMLnonT.nOptTypEqn = MMLnonT.nDconstructor ↔ False) ∧ (MMLnonT.nOptTypEqn = MMLnonT.nDType ↔ False) ∧
      (MMLnonT.nOptTypEqn = MMLnonT.nConstructorName ↔ False) ∧ (MMLnonT.nOptTypEqn = MMLnonT.nCompOps ↔ False) ∧
      (MMLnonT.nOptTypEqn = MMLnonT.nAndFDecls ↔ False) ∧ (MMLnonT.nOptTypEqn = MMLnonT.nAddOps ↔ False) ∧
      (MMLnonT.nOpID = MMLnonT.nOptTypEqn ↔ False) ∧ (MMLnonT.nNonETopLevelDecs = MMLnonT.nOptTypEqn ↔ False) ∧
      (MMLnonT.nMultOps = MMLnonT.nOptTypEqn ↔ False) ∧ (MMLnonT.nModPath = MMLnonT.nOptTypEqn ↔ False) ∧
      (MMLnonT.nListOps = MMLnonT.nOptTypEqn ↔ False) ∧ (MMLnonT.nLetDecs = MMLnonT.nOptTypEqn ↔ False) ∧
      (MMLnonT.nLetDec = MMLnonT.nOptTypEqn ↔ False) ∧ (MMLnonT.nFQV = MMLnonT.nOptTypEqn ↔ False) ∧
      (MMLnonT.nFDecl = MMLnonT.nOptTypEqn ↔ False) ∧ (MMLnonT.nEtyped = MMLnonT.nOptTypEqn ↔ False) ∧
      (MMLnonT.nEtuple = MMLnonT.nOptTypEqn ↔ False) ∧ (MMLnonT.nEseq = MMLnonT.nOptTypEqn ↔ False) ∧
      (MMLnonT.nErel = MMLnonT.nOptTypEqn ↔ False) ∧ (MMLnonT.nEmult = MMLnonT.nOptTypEqn ↔ False) ∧
      (MMLnonT.nElogicOR = MMLnonT.nOptTypEqn ↔ False) ∧ (MMLnonT.nElogicAND = MMLnonT.nOptTypEqn ↔ False) ∧
      (MMLnonT.nEliteral = MMLnonT.nOptTypEqn ↔ False) ∧ (MMLnonT.nElistop = MMLnonT.nOptTypEqn ↔ False) ∧
      (MMLnonT.nElist2 = MMLnonT.nOptTypEqn ↔ False) ∧ (MMLnonT.nElist1 = MMLnonT.nOptTypEqn ↔ False) ∧
      (MMLnonT.nEhandle = MMLnonT.nOptTypEqn ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nOptTypEqn ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nOptTypEqn ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nOptTypEqn ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nOptTypEqn ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nOptTypEqn ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nOptTypEqn ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nOptTypEqn ↔ False) ∧
      (MMLnonT.nDtypeDecl = MMLnonT.nOptTypEqn ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nOptTypEqn ↔ False) ∧
      (MMLnonT.nDecls = MMLnonT.nOptTypEqn ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nOptTypEqn ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nOptTypEqn ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nOptTypEqn ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nOptTypEqn ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nOptTypEqn ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nOptTypEqn ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nOptTypEqn ↔ False) ∧
      (MMLnonT.nOpID = MMLnonT.nNonETopLevelDecs ↔ False) ∧ (MMLnonT.nOpID = MMLnonT.nMultOps ↔ False) ∧
      (MMLnonT.nOpID = MMLnonT.nModPath ↔ False) ∧ (MMLnonT.nOpID = MMLnonT.nListOps ↔ False) ∧
      (MMLnonT.nOpID = MMLnonT.nLetDecs ↔ False) ∧ (MMLnonT.nOpID = MMLnonT.nLetDec ↔ False) ∧
      tail83
    let tail81 : Prop :=
      (MMLnonT.nEhandle = MMLnonT.nOptionalSignatureAscription ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nOptionalSignatureAscription ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nOptionalSignatureAscription ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nOptionalSignatureAscription ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nOptionalSignatureAscription ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nOptionalSignatureAscription ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nOptionalSignatureAscription ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nOptionalSignatureAscription ↔ False) ∧
      (MMLnonT.nDtypeDecl = MMLnonT.nOptionalSignatureAscription ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nOptionalSignatureAscription ↔ False) ∧
      (MMLnonT.nDecls = MMLnonT.nOptionalSignatureAscription ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nOptionalSignatureAscription ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nOptionalSignatureAscription ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nOptionalSignatureAscription ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nOptionalSignatureAscription ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nOptionalSignatureAscription ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nOptionalSignatureAscription ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nOptionalSignatureAscription ↔ False) ∧
      (MMLnonT.nOptTypEqn = MMLnonT.nOpID ↔ False) ∧ (MMLnonT.nOptTypEqn = MMLnonT.nNonETopLevelDecs ↔ False) ∧
      (MMLnonT.nOptTypEqn = MMLnonT.nMultOps ↔ False) ∧ (MMLnonT.nOptTypEqn = MMLnonT.nModPath ↔ False) ∧
      (MMLnonT.nOptTypEqn = MMLnonT.nListOps ↔ False) ∧ (MMLnonT.nOptTypEqn = MMLnonT.nLetDecs ↔ False) ∧
      (MMLnonT.nOptTypEqn = MMLnonT.nLetDec ↔ False) ∧ (MMLnonT.nOptTypEqn = MMLnonT.nFQV ↔ False) ∧
      (MMLnonT.nOptTypEqn = MMLnonT.nFDecl ↔ False) ∧ (MMLnonT.nOptTypEqn = MMLnonT.nEtyped ↔ False) ∧
      (MMLnonT.nOptTypEqn = MMLnonT.nEtuple ↔ False) ∧ (MMLnonT.nOptTypEqn = MMLnonT.nEseq ↔ False) ∧
      (MMLnonT.nOptTypEqn = MMLnonT.nErel ↔ False) ∧ (MMLnonT.nOptTypEqn = MMLnonT.nEmult ↔ False) ∧
      (MMLnonT.nOptTypEqn = MMLnonT.nElogicOR ↔ False) ∧ (MMLnonT.nOptTypEqn = MMLnonT.nElogicAND ↔ False) ∧
      (MMLnonT.nOptTypEqn = MMLnonT.nEliteral ↔ False) ∧ (MMLnonT.nOptTypEqn = MMLnonT.nElistop ↔ False) ∧
      (MMLnonT.nOptTypEqn = MMLnonT.nElist2 ↔ False) ∧ (MMLnonT.nOptTypEqn = MMLnonT.nElist1 ↔ False) ∧
      (MMLnonT.nOptTypEqn = MMLnonT.nEhandle ↔ False) ∧ (MMLnonT.nOptTypEqn = MMLnonT.nEcomp ↔ False) ∧
      (MMLnonT.nOptTypEqn = MMLnonT.nEbefore ↔ False) ∧ (MMLnonT.nOptTypEqn = MMLnonT.nEbase ↔ False) ∧
      (MMLnonT.nOptTypEqn = MMLnonT.nEapp ↔ False) ∧ (MMLnonT.nOptTypEqn = MMLnonT.nEadd ↔ False) ∧
      (MMLnonT.nOptTypEqn = MMLnonT.nE ↔ False) ∧ (MMLnonT.nOptTypEqn = MMLnonT.nDtypeDecls ↔ False) ∧
      (MMLnonT.nOptTypEqn = MMLnonT.nDtypeDecl ↔ False) ∧ (MMLnonT.nOptTypEqn = MMLnonT.nDtypeCons ↔ False) ∧
      (MMLnonT.nOptTypEqn = MMLnonT.nDecls ↔ False) ∧ (MMLnonT.nOptTypEqn = MMLnonT.nDecl ↔ False) ∧
      tail82
    let tail80 : Prop :=
      (MMLnonT.nOptionalSignatureAscription = MMLnonT.nEtyped ↔ False) ∧ (MMLnonT.nOptionalSignatureAscription = MMLnonT.nEtuple ↔ False) ∧
      (MMLnonT.nOptionalSignatureAscription = MMLnonT.nEseq ↔ False) ∧ (MMLnonT.nOptionalSignatureAscription = MMLnonT.nErel ↔ False) ∧
      (MMLnonT.nOptionalSignatureAscription = MMLnonT.nEmult ↔ False) ∧ (MMLnonT.nOptionalSignatureAscription = MMLnonT.nElogicOR ↔ False) ∧
      (MMLnonT.nOptionalSignatureAscription = MMLnonT.nElogicAND ↔ False) ∧ (MMLnonT.nOptionalSignatureAscription = MMLnonT.nEliteral ↔ False) ∧
      (MMLnonT.nOptionalSignatureAscription = MMLnonT.nElistop ↔ False) ∧ (MMLnonT.nOptionalSignatureAscription = MMLnonT.nElist2 ↔ False) ∧
      (MMLnonT.nOptionalSignatureAscription = MMLnonT.nElist1 ↔ False) ∧ (MMLnonT.nOptionalSignatureAscription = MMLnonT.nEhandle ↔ False) ∧
      (MMLnonT.nOptionalSignatureAscription = MMLnonT.nEcomp ↔ False) ∧ (MMLnonT.nOptionalSignatureAscription = MMLnonT.nEbefore ↔ False) ∧
      (MMLnonT.nOptionalSignatureAscription = MMLnonT.nEbase ↔ False) ∧ (MMLnonT.nOptionalSignatureAscription = MMLnonT.nEapp ↔ False) ∧
      (MMLnonT.nOptionalSignatureAscription = MMLnonT.nEadd ↔ False) ∧ (MMLnonT.nOptionalSignatureAscription = MMLnonT.nE ↔ False) ∧
      (MMLnonT.nOptionalSignatureAscription = MMLnonT.nDtypeDecls ↔ False) ∧ (MMLnonT.nOptionalSignatureAscription = MMLnonT.nDtypeDecl ↔ False) ∧
      (MMLnonT.nOptionalSignatureAscription = MMLnonT.nDtypeCons ↔ False) ∧ (MMLnonT.nOptionalSignatureAscription = MMLnonT.nDecls ↔ False) ∧
      (MMLnonT.nOptionalSignatureAscription = MMLnonT.nDecl ↔ False) ∧ (MMLnonT.nOptionalSignatureAscription = MMLnonT.nDconstructor ↔ False) ∧
      (MMLnonT.nOptionalSignatureAscription = MMLnonT.nDType ↔ False) ∧ (MMLnonT.nOptionalSignatureAscription = MMLnonT.nConstructorName ↔ False) ∧
      (MMLnonT.nOptionalSignatureAscription = MMLnonT.nCompOps ↔ False) ∧ (MMLnonT.nOptionalSignatureAscription = MMLnonT.nAndFDecls ↔ False) ∧
      (MMLnonT.nOptionalSignatureAscription = MMLnonT.nAddOps ↔ False) ∧ (MMLnonT.nOptTypEqn = MMLnonT.nOptionalSignatureAscription ↔ False) ∧
      (MMLnonT.nOpID = MMLnonT.nOptionalSignatureAscription ↔ False) ∧ (MMLnonT.nNonETopLevelDecs = MMLnonT.nOptionalSignatureAscription ↔ False) ∧
      (MMLnonT.nMultOps = MMLnonT.nOptionalSignatureAscription ↔ False) ∧ (MMLnonT.nModPath = MMLnonT.nOptionalSignatureAscription ↔ False) ∧
      (MMLnonT.nListOps = MMLnonT.nOptionalSignatureAscription ↔ False) ∧ (MMLnonT.nLetDecs = MMLnonT.nOptionalSignatureAscription ↔ False) ∧
      (MMLnonT.nLetDec = MMLnonT.nOptionalSignatureAscription ↔ False) ∧ (MMLnonT.nFQV = MMLnonT.nOptionalSignatureAscription ↔ False) ∧
      (MMLnonT.nFDecl = MMLnonT.nOptionalSignatureAscription ↔ False) ∧ (MMLnonT.nEtyped = MMLnonT.nOptionalSignatureAscription ↔ False) ∧
      (MMLnonT.nEtuple = MMLnonT.nOptionalSignatureAscription ↔ False) ∧ (MMLnonT.nEseq = MMLnonT.nOptionalSignatureAscription ↔ False) ∧
      (MMLnonT.nErel = MMLnonT.nOptionalSignatureAscription ↔ False) ∧ (MMLnonT.nEmult = MMLnonT.nOptionalSignatureAscription ↔ False) ∧
      (MMLnonT.nElogicOR = MMLnonT.nOptionalSignatureAscription ↔ False) ∧ (MMLnonT.nElogicAND = MMLnonT.nOptionalSignatureAscription ↔ False) ∧
      (MMLnonT.nEliteral = MMLnonT.nOptionalSignatureAscription ↔ False) ∧ (MMLnonT.nElistop = MMLnonT.nOptionalSignatureAscription ↔ False) ∧
      (MMLnonT.nElist2 = MMLnonT.nOptionalSignatureAscription ↔ False) ∧ (MMLnonT.nElist1 = MMLnonT.nOptionalSignatureAscription ↔ False) ∧
      tail81
    let tail79 : Prop :=
      (MMLnonT.nOptionalSignatureAscription = MMLnonT.nPConApp ↔ False) ∧ (MMLnonT.nOptTypEqn = MMLnonT.nPConApp ↔ False) ∧
      (MMLnonT.nOpID = MMLnonT.nPConApp ↔ False) ∧ (MMLnonT.nNonETopLevelDecs = MMLnonT.nPConApp ↔ False) ∧
      (MMLnonT.nMultOps = MMLnonT.nPConApp ↔ False) ∧ (MMLnonT.nModPath = MMLnonT.nPConApp ↔ False) ∧
      (MMLnonT.nListOps = MMLnonT.nPConApp ↔ False) ∧ (MMLnonT.nLetDecs = MMLnonT.nPConApp ↔ False) ∧
      (MMLnonT.nLetDec = MMLnonT.nPConApp ↔ False) ∧ (MMLnonT.nFQV = MMLnonT.nPConApp ↔ False) ∧
      (MMLnonT.nFDecl = MMLnonT.nPConApp ↔ False) ∧ (MMLnonT.nEtyped = MMLnonT.nPConApp ↔ False) ∧
      (MMLnonT.nEtuple = MMLnonT.nPConApp ↔ False) ∧ (MMLnonT.nEseq = MMLnonT.nPConApp ↔ False) ∧
      (MMLnonT.nErel = MMLnonT.nPConApp ↔ False) ∧ (MMLnonT.nEmult = MMLnonT.nPConApp ↔ False) ∧
      (MMLnonT.nElogicOR = MMLnonT.nPConApp ↔ False) ∧ (MMLnonT.nElogicAND = MMLnonT.nPConApp ↔ False) ∧
      (MMLnonT.nEliteral = MMLnonT.nPConApp ↔ False) ∧ (MMLnonT.nElistop = MMLnonT.nPConApp ↔ False) ∧
      (MMLnonT.nElist2 = MMLnonT.nPConApp ↔ False) ∧ (MMLnonT.nElist1 = MMLnonT.nPConApp ↔ False) ∧
      (MMLnonT.nEhandle = MMLnonT.nPConApp ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nPConApp ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nPConApp ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nPConApp ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nPConApp ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nPConApp ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nPConApp ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nPConApp ↔ False) ∧
      (MMLnonT.nDtypeDecl = MMLnonT.nPConApp ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nPConApp ↔ False) ∧
      (MMLnonT.nDecls = MMLnonT.nPConApp ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nPConApp ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nPConApp ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nPConApp ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nPConApp ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nPConApp ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nPConApp ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nPConApp ↔ False) ∧
      (MMLnonT.nOptionalSignatureAscription = MMLnonT.nOptTypEqn ↔ False) ∧ (MMLnonT.nOptionalSignatureAscription = MMLnonT.nOpID ↔ False) ∧
      (MMLnonT.nOptionalSignatureAscription = MMLnonT.nNonETopLevelDecs ↔ False) ∧ (MMLnonT.nOptionalSignatureAscription = MMLnonT.nMultOps ↔ False) ∧
      (MMLnonT.nOptionalSignatureAscription = MMLnonT.nModPath ↔ False) ∧ (MMLnonT.nOptionalSignatureAscription = MMLnonT.nListOps ↔ False) ∧
      (MMLnonT.nOptionalSignatureAscription = MMLnonT.nLetDecs ↔ False) ∧ (MMLnonT.nOptionalSignatureAscription = MMLnonT.nLetDec ↔ False) ∧
      (MMLnonT.nOptionalSignatureAscription = MMLnonT.nFQV ↔ False) ∧ (MMLnonT.nOptionalSignatureAscription = MMLnonT.nFDecl ↔ False) ∧
      tail80
    let tail78 : Prop :=
      (MMLnonT.nDtypeDecl = MMLnonT.nPE ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nPE ↔ False) ∧
      (MMLnonT.nDecls = MMLnonT.nPE ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nPE ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nPE ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nPE ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nPE ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nPE ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nPE ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nPE ↔ False) ∧
      (MMLnonT.nPConApp = MMLnonT.nOptionalSignatureAscription ↔ False) ∧ (MMLnonT.nPConApp = MMLnonT.nOptTypEqn ↔ False) ∧
      (MMLnonT.nPConApp = MMLnonT.nOpID ↔ False) ∧ (MMLnonT.nPConApp = MMLnonT.nNonETopLevelDecs ↔ False) ∧
      (MMLnonT.nPConApp = MMLnonT.nMultOps ↔ False) ∧ (MMLnonT.nPConApp = MMLnonT.nModPath ↔ False) ∧
      (MMLnonT.nPConApp = MMLnonT.nListOps ↔ False) ∧ (MMLnonT.nPConApp = MMLnonT.nLetDecs ↔ False) ∧
      (MMLnonT.nPConApp = MMLnonT.nLetDec ↔ False) ∧ (MMLnonT.nPConApp = MMLnonT.nFQV ↔ False) ∧
      (MMLnonT.nPConApp = MMLnonT.nFDecl ↔ False) ∧ (MMLnonT.nPConApp = MMLnonT.nEtyped ↔ False) ∧
      (MMLnonT.nPConApp = MMLnonT.nEtuple ↔ False) ∧ (MMLnonT.nPConApp = MMLnonT.nEseq ↔ False) ∧
      (MMLnonT.nPConApp = MMLnonT.nErel ↔ False) ∧ (MMLnonT.nPConApp = MMLnonT.nEmult ↔ False) ∧
      (MMLnonT.nPConApp = MMLnonT.nElogicOR ↔ False) ∧ (MMLnonT.nPConApp = MMLnonT.nElogicAND ↔ False) ∧
      (MMLnonT.nPConApp = MMLnonT.nEliteral ↔ False) ∧ (MMLnonT.nPConApp = MMLnonT.nElistop ↔ False) ∧
      (MMLnonT.nPConApp = MMLnonT.nElist2 ↔ False) ∧ (MMLnonT.nPConApp = MMLnonT.nElist1 ↔ False) ∧
      (MMLnonT.nPConApp = MMLnonT.nEhandle ↔ False) ∧ (MMLnonT.nPConApp = MMLnonT.nEcomp ↔ False) ∧
      (MMLnonT.nPConApp = MMLnonT.nEbefore ↔ False) ∧ (MMLnonT.nPConApp = MMLnonT.nEbase ↔ False) ∧
      (MMLnonT.nPConApp = MMLnonT.nEapp ↔ False) ∧ (MMLnonT.nPConApp = MMLnonT.nEadd ↔ False) ∧
      (MMLnonT.nPConApp = MMLnonT.nE ↔ False) ∧ (MMLnonT.nPConApp = MMLnonT.nDtypeDecls ↔ False) ∧
      (MMLnonT.nPConApp = MMLnonT.nDtypeDecl ↔ False) ∧ (MMLnonT.nPConApp = MMLnonT.nDtypeCons ↔ False) ∧
      (MMLnonT.nPConApp = MMLnonT.nDecls ↔ False) ∧ (MMLnonT.nPConApp = MMLnonT.nDecl ↔ False) ∧
      (MMLnonT.nPConApp = MMLnonT.nDconstructor ↔ False) ∧ (MMLnonT.nPConApp = MMLnonT.nDType ↔ False) ∧
      (MMLnonT.nPConApp = MMLnonT.nConstructorName ↔ False) ∧ (MMLnonT.nPConApp = MMLnonT.nCompOps ↔ False) ∧
      (MMLnonT.nPConApp = MMLnonT.nAndFDecls ↔ False) ∧ (MMLnonT.nPConApp = MMLnonT.nAddOps ↔ False) ∧
      tail79
    let tail77 : Prop :=
      (MMLnonT.nPE = MMLnonT.nElist1 ↔ False) ∧ (MMLnonT.nPE = MMLnonT.nEhandle ↔ False) ∧
      (MMLnonT.nPE = MMLnonT.nEcomp ↔ False) ∧ (MMLnonT.nPE = MMLnonT.nEbefore ↔ False) ∧
      (MMLnonT.nPE = MMLnonT.nEbase ↔ False) ∧ (MMLnonT.nPE = MMLnonT.nEapp ↔ False) ∧
      (MMLnonT.nPE = MMLnonT.nEadd ↔ False) ∧ (MMLnonT.nPE = MMLnonT.nE ↔ False) ∧
      (MMLnonT.nPE = MMLnonT.nDtypeDecls ↔ False) ∧ (MMLnonT.nPE = MMLnonT.nDtypeDecl ↔ False) ∧
      (MMLnonT.nPE = MMLnonT.nDtypeCons ↔ False) ∧ (MMLnonT.nPE = MMLnonT.nDecls ↔ False) ∧
      (MMLnonT.nPE = MMLnonT.nDecl ↔ False) ∧ (MMLnonT.nPE = MMLnonT.nDconstructor ↔ False) ∧
      (MMLnonT.nPE = MMLnonT.nDType ↔ False) ∧ (MMLnonT.nPE = MMLnonT.nConstructorName ↔ False) ∧
      (MMLnonT.nPE = MMLnonT.nCompOps ↔ False) ∧ (MMLnonT.nPE = MMLnonT.nAndFDecls ↔ False) ∧
      (MMLnonT.nPE = MMLnonT.nAddOps ↔ False) ∧ (MMLnonT.nPConApp = MMLnonT.nPE ↔ False) ∧
      (MMLnonT.nOptionalSignatureAscription = MMLnonT.nPE ↔ False) ∧ (MMLnonT.nOptTypEqn = MMLnonT.nPE ↔ False) ∧
      (MMLnonT.nOpID = MMLnonT.nPE ↔ False) ∧ (MMLnonT.nNonETopLevelDecs = MMLnonT.nPE ↔ False) ∧
      (MMLnonT.nMultOps = MMLnonT.nPE ↔ False) ∧ (MMLnonT.nModPath = MMLnonT.nPE ↔ False) ∧
      (MMLnonT.nListOps = MMLnonT.nPE ↔ False) ∧ (MMLnonT.nLetDecs = MMLnonT.nPE ↔ False) ∧
      (MMLnonT.nLetDec = MMLnonT.nPE ↔ False) ∧ (MMLnonT.nFQV = MMLnonT.nPE ↔ False) ∧
      (MMLnonT.nFDecl = MMLnonT.nPE ↔ False) ∧ (MMLnonT.nEtyped = MMLnonT.nPE ↔ False) ∧
      (MMLnonT.nEtuple = MMLnonT.nPE ↔ False) ∧ (MMLnonT.nEseq = MMLnonT.nPE ↔ False) ∧
      (MMLnonT.nErel = MMLnonT.nPE ↔ False) ∧ (MMLnonT.nEmult = MMLnonT.nPE ↔ False) ∧
      (MMLnonT.nElogicOR = MMLnonT.nPE ↔ False) ∧ (MMLnonT.nElogicAND = MMLnonT.nPE ↔ False) ∧
      (MMLnonT.nEliteral = MMLnonT.nPE ↔ False) ∧ (MMLnonT.nElistop = MMLnonT.nPE ↔ False) ∧
      (MMLnonT.nElist2 = MMLnonT.nPE ↔ False) ∧ (MMLnonT.nElist1 = MMLnonT.nPE ↔ False) ∧
      (MMLnonT.nEhandle = MMLnonT.nPE ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nPE ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nPE ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nPE ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nPE ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nPE ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nPE ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nPE ↔ False) ∧
      tail78
    let tail76 : Prop :=
      (MMLnonT.nEtuple = MMLnonT.nPEs ↔ False) ∧ (MMLnonT.nEseq = MMLnonT.nPEs ↔ False) ∧
      (MMLnonT.nErel = MMLnonT.nPEs ↔ False) ∧ (MMLnonT.nEmult = MMLnonT.nPEs ↔ False) ∧
      (MMLnonT.nElogicOR = MMLnonT.nPEs ↔ False) ∧ (MMLnonT.nElogicAND = MMLnonT.nPEs ↔ False) ∧
      (MMLnonT.nEliteral = MMLnonT.nPEs ↔ False) ∧ (MMLnonT.nElistop = MMLnonT.nPEs ↔ False) ∧
      (MMLnonT.nElist2 = MMLnonT.nPEs ↔ False) ∧ (MMLnonT.nElist1 = MMLnonT.nPEs ↔ False) ∧
      (MMLnonT.nEhandle = MMLnonT.nPEs ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nPEs ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nPEs ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nPEs ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nPEs ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nPEs ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nPEs ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nPEs ↔ False) ∧
      (MMLnonT.nDtypeDecl = MMLnonT.nPEs ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nPEs ↔ False) ∧
      (MMLnonT.nDecls = MMLnonT.nPEs ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nPEs ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nPEs ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nPEs ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nPEs ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nPEs ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nPEs ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nPEs ↔ False) ∧
      (MMLnonT.nPE = MMLnonT.nPConApp ↔ False) ∧ (MMLnonT.nPE = MMLnonT.nOptionalSignatureAscription ↔ False) ∧
      (MMLnonT.nPE = MMLnonT.nOptTypEqn ↔ False) ∧ (MMLnonT.nPE = MMLnonT.nOpID ↔ False) ∧
      (MMLnonT.nPE = MMLnonT.nNonETopLevelDecs ↔ False) ∧ (MMLnonT.nPE = MMLnonT.nMultOps ↔ False) ∧
      (MMLnonT.nPE = MMLnonT.nModPath ↔ False) ∧ (MMLnonT.nPE = MMLnonT.nListOps ↔ False) ∧
      (MMLnonT.nPE = MMLnonT.nLetDecs ↔ False) ∧ (MMLnonT.nPE = MMLnonT.nLetDec ↔ False) ∧
      (MMLnonT.nPE = MMLnonT.nFQV ↔ False) ∧ (MMLnonT.nPE = MMLnonT.nFDecl ↔ False) ∧
      (MMLnonT.nPE = MMLnonT.nEtyped ↔ False) ∧ (MMLnonT.nPE = MMLnonT.nEtuple ↔ False) ∧
      (MMLnonT.nPE = MMLnonT.nEseq ↔ False) ∧ (MMLnonT.nPE = MMLnonT.nErel ↔ False) ∧
      (MMLnonT.nPE = MMLnonT.nEmult ↔ False) ∧ (MMLnonT.nPE = MMLnonT.nElogicOR ↔ False) ∧
      (MMLnonT.nPE = MMLnonT.nElogicAND ↔ False) ∧ (MMLnonT.nPE = MMLnonT.nEliteral ↔ False) ∧
      (MMLnonT.nPE = MMLnonT.nElistop ↔ False) ∧ (MMLnonT.nPE = MMLnonT.nElist2 ↔ False) ∧
      tail77
    let tail75 : Prop :=
      (MMLnonT.nPEs = MMLnonT.nMultOps ↔ False) ∧ (MMLnonT.nPEs = MMLnonT.nModPath ↔ False) ∧
      (MMLnonT.nPEs = MMLnonT.nListOps ↔ False) ∧ (MMLnonT.nPEs = MMLnonT.nLetDecs ↔ False) ∧
      (MMLnonT.nPEs = MMLnonT.nLetDec ↔ False) ∧ (MMLnonT.nPEs = MMLnonT.nFQV ↔ False) ∧
      (MMLnonT.nPEs = MMLnonT.nFDecl ↔ False) ∧ (MMLnonT.nPEs = MMLnonT.nEtyped ↔ False) ∧
      (MMLnonT.nPEs = MMLnonT.nEtuple ↔ False) ∧ (MMLnonT.nPEs = MMLnonT.nEseq ↔ False) ∧
      (MMLnonT.nPEs = MMLnonT.nErel ↔ False) ∧ (MMLnonT.nPEs = MMLnonT.nEmult ↔ False) ∧
      (MMLnonT.nPEs = MMLnonT.nElogicOR ↔ False) ∧ (MMLnonT.nPEs = MMLnonT.nElogicAND ↔ False) ∧
      (MMLnonT.nPEs = MMLnonT.nEliteral ↔ False) ∧ (MMLnonT.nPEs = MMLnonT.nElistop ↔ False) ∧
      (MMLnonT.nPEs = MMLnonT.nElist2 ↔ False) ∧ (MMLnonT.nPEs = MMLnonT.nElist1 ↔ False) ∧
      (MMLnonT.nPEs = MMLnonT.nEhandle ↔ False) ∧ (MMLnonT.nPEs = MMLnonT.nEcomp ↔ False) ∧
      (MMLnonT.nPEs = MMLnonT.nEbefore ↔ False) ∧ (MMLnonT.nPEs = MMLnonT.nEbase ↔ False) ∧
      (MMLnonT.nPEs = MMLnonT.nEapp ↔ False) ∧ (MMLnonT.nPEs = MMLnonT.nEadd ↔ False) ∧
      (MMLnonT.nPEs = MMLnonT.nE ↔ False) ∧ (MMLnonT.nPEs = MMLnonT.nDtypeDecls ↔ False) ∧
      (MMLnonT.nPEs = MMLnonT.nDtypeDecl ↔ False) ∧ (MMLnonT.nPEs = MMLnonT.nDtypeCons ↔ False) ∧
      (MMLnonT.nPEs = MMLnonT.nDecls ↔ False) ∧ (MMLnonT.nPEs = MMLnonT.nDecl ↔ False) ∧
      (MMLnonT.nPEs = MMLnonT.nDconstructor ↔ False) ∧ (MMLnonT.nPEs = MMLnonT.nDType ↔ False) ∧
      (MMLnonT.nPEs = MMLnonT.nConstructorName ↔ False) ∧ (MMLnonT.nPEs = MMLnonT.nCompOps ↔ False) ∧
      (MMLnonT.nPEs = MMLnonT.nAndFDecls ↔ False) ∧ (MMLnonT.nPEs = MMLnonT.nAddOps ↔ False) ∧
      (MMLnonT.nPE = MMLnonT.nPEs ↔ False) ∧ (MMLnonT.nPConApp = MMLnonT.nPEs ↔ False) ∧
      (MMLnonT.nOptionalSignatureAscription = MMLnonT.nPEs ↔ False) ∧ (MMLnonT.nOptTypEqn = MMLnonT.nPEs ↔ False) ∧
      (MMLnonT.nOpID = MMLnonT.nPEs ↔ False) ∧ (MMLnonT.nNonETopLevelDecs = MMLnonT.nPEs ↔ False) ∧
      (MMLnonT.nMultOps = MMLnonT.nPEs ↔ False) ∧ (MMLnonT.nModPath = MMLnonT.nPEs ↔ False) ∧
      (MMLnonT.nListOps = MMLnonT.nPEs ↔ False) ∧ (MMLnonT.nLetDecs = MMLnonT.nPEs ↔ False) ∧
      (MMLnonT.nLetDec = MMLnonT.nPEs ↔ False) ∧ (MMLnonT.nFQV = MMLnonT.nPEs ↔ False) ∧
      (MMLnonT.nFDecl = MMLnonT.nPEs ↔ False) ∧ (MMLnonT.nEtyped = MMLnonT.nPEs ↔ False) ∧
      tail76
    let tail74 : Prop :=
      (MMLnonT.nPEsfx = MMLnonT.nAddOps ↔ False) ∧ (MMLnonT.nPEs = MMLnonT.nPEsfx ↔ False) ∧
      (MMLnonT.nPE = MMLnonT.nPEsfx ↔ False) ∧ (MMLnonT.nPConApp = MMLnonT.nPEsfx ↔ False) ∧
      (MMLnonT.nOptionalSignatureAscription = MMLnonT.nPEsfx ↔ False) ∧ (MMLnonT.nOptTypEqn = MMLnonT.nPEsfx ↔ False) ∧
      (MMLnonT.nOpID = MMLnonT.nPEsfx ↔ False) ∧ (MMLnonT.nNonETopLevelDecs = MMLnonT.nPEsfx ↔ False) ∧
      (MMLnonT.nMultOps = MMLnonT.nPEsfx ↔ False) ∧ (MMLnonT.nModPath = MMLnonT.nPEsfx ↔ False) ∧
      (MMLnonT.nListOps = MMLnonT.nPEsfx ↔ False) ∧ (MMLnonT.nLetDecs = MMLnonT.nPEsfx ↔ False) ∧
      (MMLnonT.nLetDec = MMLnonT.nPEsfx ↔ False) ∧ (MMLnonT.nFQV = MMLnonT.nPEsfx ↔ False) ∧
      (MMLnonT.nFDecl = MMLnonT.nPEsfx ↔ False) ∧ (MMLnonT.nEtyped = MMLnonT.nPEsfx ↔ False) ∧
      (MMLnonT.nEtuple = MMLnonT.nPEsfx ↔ False) ∧ (MMLnonT.nEseq = MMLnonT.nPEsfx ↔ False) ∧
      (MMLnonT.nErel = MMLnonT.nPEsfx ↔ False) ∧ (MMLnonT.nEmult = MMLnonT.nPEsfx ↔ False) ∧
      (MMLnonT.nElogicOR = MMLnonT.nPEsfx ↔ False) ∧ (MMLnonT.nElogicAND = MMLnonT.nPEsfx ↔ False) ∧
      (MMLnonT.nEliteral = MMLnonT.nPEsfx ↔ False) ∧ (MMLnonT.nElistop = MMLnonT.nPEsfx ↔ False) ∧
      (MMLnonT.nElist2 = MMLnonT.nPEsfx ↔ False) ∧ (MMLnonT.nElist1 = MMLnonT.nPEsfx ↔ False) ∧
      (MMLnonT.nEhandle = MMLnonT.nPEsfx ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nPEsfx ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nPEsfx ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nPEsfx ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nPEsfx ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nPEsfx ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nPEsfx ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nPEsfx ↔ False) ∧
      (MMLnonT.nDtypeDecl = MMLnonT.nPEsfx ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nPEsfx ↔ False) ∧
      (MMLnonT.nDecls = MMLnonT.nPEsfx ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nPEsfx ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nPEsfx ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nPEsfx ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nPEsfx ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nPEsfx ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nPEsfx ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nPEsfx ↔ False) ∧
      (MMLnonT.nPEs = MMLnonT.nPE ↔ False) ∧ (MMLnonT.nPEs = MMLnonT.nPConApp ↔ False) ∧
      (MMLnonT.nPEs = MMLnonT.nOptionalSignatureAscription ↔ False) ∧ (MMLnonT.nPEs = MMLnonT.nOptTypEqn ↔ False) ∧
      (MMLnonT.nPEs = MMLnonT.nOpID ↔ False) ∧ (MMLnonT.nPEs = MMLnonT.nNonETopLevelDecs ↔ False) ∧
      tail75
    let tail73 : Prop :=
      (MMLnonT.nDecls = MMLnonT.nPTbase ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nPTbase ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nPTbase ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nPTbase ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nPTbase ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nPTbase ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nPTbase ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nPTbase ↔ False) ∧
      (MMLnonT.nPEsfx = MMLnonT.nPEs ↔ False) ∧ (MMLnonT.nPEsfx = MMLnonT.nPE ↔ False) ∧
      (MMLnonT.nPEsfx = MMLnonT.nPConApp ↔ False) ∧ (MMLnonT.nPEsfx = MMLnonT.nOptionalSignatureAscription ↔ False) ∧
      (MMLnonT.nPEsfx = MMLnonT.nOptTypEqn ↔ False) ∧ (MMLnonT.nPEsfx = MMLnonT.nOpID ↔ False) ∧
      (MMLnonT.nPEsfx = MMLnonT.nNonETopLevelDecs ↔ False) ∧ (MMLnonT.nPEsfx = MMLnonT.nMultOps ↔ False) ∧
      (MMLnonT.nPEsfx = MMLnonT.nModPath ↔ False) ∧ (MMLnonT.nPEsfx = MMLnonT.nListOps ↔ False) ∧
      (MMLnonT.nPEsfx = MMLnonT.nLetDecs ↔ False) ∧ (MMLnonT.nPEsfx = MMLnonT.nLetDec ↔ False) ∧
      (MMLnonT.nPEsfx = MMLnonT.nFQV ↔ False) ∧ (MMLnonT.nPEsfx = MMLnonT.nFDecl ↔ False) ∧
      (MMLnonT.nPEsfx = MMLnonT.nEtyped ↔ False) ∧ (MMLnonT.nPEsfx = MMLnonT.nEtuple ↔ False) ∧
      (MMLnonT.nPEsfx = MMLnonT.nEseq ↔ False) ∧ (MMLnonT.nPEsfx = MMLnonT.nErel ↔ False) ∧
      (MMLnonT.nPEsfx = MMLnonT.nEmult ↔ False) ∧ (MMLnonT.nPEsfx = MMLnonT.nElogicOR ↔ False) ∧
      (MMLnonT.nPEsfx = MMLnonT.nElogicAND ↔ False) ∧ (MMLnonT.nPEsfx = MMLnonT.nEliteral ↔ False) ∧
      (MMLnonT.nPEsfx = MMLnonT.nElistop ↔ False) ∧ (MMLnonT.nPEsfx = MMLnonT.nElist2 ↔ False) ∧
      (MMLnonT.nPEsfx = MMLnonT.nElist1 ↔ False) ∧ (MMLnonT.nPEsfx = MMLnonT.nEhandle ↔ False) ∧
      (MMLnonT.nPEsfx = MMLnonT.nEcomp ↔ False) ∧ (MMLnonT.nPEsfx = MMLnonT.nEbefore ↔ False) ∧
      (MMLnonT.nPEsfx = MMLnonT.nEbase ↔ False) ∧ (MMLnonT.nPEsfx = MMLnonT.nEapp ↔ False) ∧
      (MMLnonT.nPEsfx = MMLnonT.nEadd ↔ False) ∧ (MMLnonT.nPEsfx = MMLnonT.nE ↔ False) ∧
      (MMLnonT.nPEsfx = MMLnonT.nDtypeDecls ↔ False) ∧ (MMLnonT.nPEsfx = MMLnonT.nDtypeDecl ↔ False) ∧
      (MMLnonT.nPEsfx = MMLnonT.nDtypeCons ↔ False) ∧ (MMLnonT.nPEsfx = MMLnonT.nDecls ↔ False) ∧
      (MMLnonT.nPEsfx = MMLnonT.nDecl ↔ False) ∧ (MMLnonT.nPEsfx = MMLnonT.nDconstructor ↔ False) ∧
      (MMLnonT.nPEsfx = MMLnonT.nDType ↔ False) ∧ (MMLnonT.nPEsfx = MMLnonT.nConstructorName ↔ False) ∧
      (MMLnonT.nPEsfx = MMLnonT.nCompOps ↔ False) ∧ (MMLnonT.nPEsfx = MMLnonT.nAndFDecls ↔ False) ∧
      tail74
    let tail72 : Prop :=
      (MMLnonT.nPTbase = MMLnonT.nEapp ↔ False) ∧ (MMLnonT.nPTbase = MMLnonT.nEadd ↔ False) ∧
      (MMLnonT.nPTbase = MMLnonT.nE ↔ False) ∧ (MMLnonT.nPTbase = MMLnonT.nDtypeDecls ↔ False) ∧
      (MMLnonT.nPTbase = MMLnonT.nDtypeDecl ↔ False) ∧ (MMLnonT.nPTbase = MMLnonT.nDtypeCons ↔ False) ∧
      (MMLnonT.nPTbase = MMLnonT.nDecls ↔ False) ∧ (MMLnonT.nPTbase = MMLnonT.nDecl ↔ False) ∧
      (MMLnonT.nPTbase = MMLnonT.nDconstructor ↔ False) ∧ (MMLnonT.nPTbase = MMLnonT.nDType ↔ False) ∧
      (MMLnonT.nPTbase = MMLnonT.nConstructorName ↔ False) ∧ (MMLnonT.nPTbase = MMLnonT.nCompOps ↔ False) ∧
      (MMLnonT.nPTbase = MMLnonT.nAndFDecls ↔ False) ∧ (MMLnonT.nPTbase = MMLnonT.nAddOps ↔ False) ∧
      (MMLnonT.nPEsfx = MMLnonT.nPTbase ↔ False) ∧ (MMLnonT.nPEs = MMLnonT.nPTbase ↔ False) ∧
      (MMLnonT.nPE = MMLnonT.nPTbase ↔ False) ∧ (MMLnonT.nPConApp = MMLnonT.nPTbase ↔ False) ∧
      (MMLnonT.nOptionalSignatureAscription = MMLnonT.nPTbase ↔ False) ∧ (MMLnonT.nOptTypEqn = MMLnonT.nPTbase ↔ False) ∧
      (MMLnonT.nOpID = MMLnonT.nPTbase ↔ False) ∧ (MMLnonT.nNonETopLevelDecs = MMLnonT.nPTbase ↔ False) ∧
      (MMLnonT.nMultOps = MMLnonT.nPTbase ↔ False) ∧ (MMLnonT.nModPath = MMLnonT.nPTbase ↔ False) ∧
      (MMLnonT.nListOps = MMLnonT.nPTbase ↔ False) ∧ (MMLnonT.nLetDecs = MMLnonT.nPTbase ↔ False) ∧
      (MMLnonT.nLetDec = MMLnonT.nPTbase ↔ False) ∧ (MMLnonT.nFQV = MMLnonT.nPTbase ↔ False) ∧
      (MMLnonT.nFDecl = MMLnonT.nPTbase ↔ False) ∧ (MMLnonT.nEtyped = MMLnonT.nPTbase ↔ False) ∧
      (MMLnonT.nEtuple = MMLnonT.nPTbase ↔ False) ∧ (MMLnonT.nEseq = MMLnonT.nPTbase ↔ False) ∧
      (MMLnonT.nErel = MMLnonT.nPTbase ↔ False) ∧ (MMLnonT.nEmult = MMLnonT.nPTbase ↔ False) ∧
      (MMLnonT.nElogicOR = MMLnonT.nPTbase ↔ False) ∧ (MMLnonT.nElogicAND = MMLnonT.nPTbase ↔ False) ∧
      (MMLnonT.nEliteral = MMLnonT.nPTbase ↔ False) ∧ (MMLnonT.nElistop = MMLnonT.nPTbase ↔ False) ∧
      (MMLnonT.nElist2 = MMLnonT.nPTbase ↔ False) ∧ (MMLnonT.nElist1 = MMLnonT.nPTbase ↔ False) ∧
      (MMLnonT.nEhandle = MMLnonT.nPTbase ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nPTbase ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nPTbase ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nPTbase ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nPTbase ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nPTbase ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nPTbase ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nPTbase ↔ False) ∧
      (MMLnonT.nDtypeDecl = MMLnonT.nPTbase ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nPTbase ↔ False) ∧
      tail73
    let tail71 : Prop :=
      (MMLnonT.nElist2 = MMLnonT.nPType ↔ False) ∧ (MMLnonT.nElist1 = MMLnonT.nPType ↔ False) ∧
      (MMLnonT.nEhandle = MMLnonT.nPType ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nPType ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nPType ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nPType ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nPType ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nPType ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nPType ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nPType ↔ False) ∧
      (MMLnonT.nDtypeDecl = MMLnonT.nPType ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nPType ↔ False) ∧
      (MMLnonT.nDecls = MMLnonT.nPType ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nPType ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nPType ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nPType ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nPType ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nPType ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nPType ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nPType ↔ False) ∧
      (MMLnonT.nPTbase = MMLnonT.nPEsfx ↔ False) ∧ (MMLnonT.nPTbase = MMLnonT.nPEs ↔ False) ∧
      (MMLnonT.nPTbase = MMLnonT.nPE ↔ False) ∧ (MMLnonT.nPTbase = MMLnonT.nPConApp ↔ False) ∧
      (MMLnonT.nPTbase = MMLnonT.nOptionalSignatureAscription ↔ False) ∧ (MMLnonT.nPTbase = MMLnonT.nOptTypEqn ↔ False) ∧
      (MMLnonT.nPTbase = MMLnonT.nOpID ↔ False) ∧ (MMLnonT.nPTbase = MMLnonT.nNonETopLevelDecs ↔ False) ∧
      (MMLnonT.nPTbase = MMLnonT.nMultOps ↔ False) ∧ (MMLnonT.nPTbase = MMLnonT.nModPath ↔ False) ∧
      (MMLnonT.nPTbase = MMLnonT.nListOps ↔ False) ∧ (MMLnonT.nPTbase = MMLnonT.nLetDecs ↔ False) ∧
      (MMLnonT.nPTbase = MMLnonT.nLetDec ↔ False) ∧ (MMLnonT.nPTbase = MMLnonT.nFQV ↔ False) ∧
      (MMLnonT.nPTbase = MMLnonT.nFDecl ↔ False) ∧ (MMLnonT.nPTbase = MMLnonT.nEtyped ↔ False) ∧
      (MMLnonT.nPTbase = MMLnonT.nEtuple ↔ False) ∧ (MMLnonT.nPTbase = MMLnonT.nEseq ↔ False) ∧
      (MMLnonT.nPTbase = MMLnonT.nErel ↔ False) ∧ (MMLnonT.nPTbase = MMLnonT.nEmult ↔ False) ∧
      (MMLnonT.nPTbase = MMLnonT.nElogicOR ↔ False) ∧ (MMLnonT.nPTbase = MMLnonT.nElogicAND ↔ False) ∧
      (MMLnonT.nPTbase = MMLnonT.nEliteral ↔ False) ∧ (MMLnonT.nPTbase = MMLnonT.nElistop ↔ False) ∧
      (MMLnonT.nPTbase = MMLnonT.nElist2 ↔ False) ∧ (MMLnonT.nPTbase = MMLnonT.nElist1 ↔ False) ∧
      (MMLnonT.nPTbase = MMLnonT.nEhandle ↔ False) ∧ (MMLnonT.nPTbase = MMLnonT.nEcomp ↔ False) ∧
      (MMLnonT.nPTbase = MMLnonT.nEbefore ↔ False) ∧ (MMLnonT.nPTbase = MMLnonT.nEbase ↔ False) ∧
      tail72
    let tail70 : Prop :=
      (MMLnonT.nPType = MMLnonT.nEmult ↔ False) ∧ (MMLnonT.nPType = MMLnonT.nElogicOR ↔ False) ∧
      (MMLnonT.nPType = MMLnonT.nElogicAND ↔ False) ∧ (MMLnonT.nPType = MMLnonT.nEliteral ↔ False) ∧
      (MMLnonT.nPType = MMLnonT.nElistop ↔ False) ∧ (MMLnonT.nPType = MMLnonT.nElist2 ↔ False) ∧
      (MMLnonT.nPType = MMLnonT.nElist1 ↔ False) ∧ (MMLnonT.nPType = MMLnonT.nEhandle ↔ False) ∧
      (MMLnonT.nPType = MMLnonT.nEcomp ↔ False) ∧ (MMLnonT.nPType = MMLnonT.nEbefore ↔ False) ∧
      (MMLnonT.nPType = MMLnonT.nEbase ↔ False) ∧ (MMLnonT.nPType = MMLnonT.nEapp ↔ False) ∧
      (MMLnonT.nPType = MMLnonT.nEadd ↔ False) ∧ (MMLnonT.nPType = MMLnonT.nE ↔ False) ∧
      (MMLnonT.nPType = MMLnonT.nDtypeDecls ↔ False) ∧ (MMLnonT.nPType = MMLnonT.nDtypeDecl ↔ False) ∧
      (MMLnonT.nPType = MMLnonT.nDtypeCons ↔ False) ∧ (MMLnonT.nPType = MMLnonT.nDecls ↔ False) ∧
      (MMLnonT.nPType = MMLnonT.nDecl ↔ False) ∧ (MMLnonT.nPType = MMLnonT.nDconstructor ↔ False) ∧
      (MMLnonT.nPType = MMLnonT.nDType ↔ False) ∧ (MMLnonT.nPType = MMLnonT.nConstructorName ↔ False) ∧
      (MMLnonT.nPType = MMLnonT.nCompOps ↔ False) ∧ (MMLnonT.nPType = MMLnonT.nAndFDecls ↔ False) ∧
      (MMLnonT.nPType = MMLnonT.nAddOps ↔ False) ∧ (MMLnonT.nPTbase = MMLnonT.nPType ↔ False) ∧
      (MMLnonT.nPEsfx = MMLnonT.nPType ↔ False) ∧ (MMLnonT.nPEs = MMLnonT.nPType ↔ False) ∧
      (MMLnonT.nPE = MMLnonT.nPType ↔ False) ∧ (MMLnonT.nPConApp = MMLnonT.nPType ↔ False) ∧
      (MMLnonT.nOptionalSignatureAscription = MMLnonT.nPType ↔ False) ∧ (MMLnonT.nOptTypEqn = MMLnonT.nPType ↔ False) ∧
      (MMLnonT.nOpID = MMLnonT.nPType ↔ False) ∧ (MMLnonT.nNonETopLevelDecs = MMLnonT.nPType ↔ False) ∧
      (MMLnonT.nMultOps = MMLnonT.nPType ↔ False) ∧ (MMLnonT.nModPath = MMLnonT.nPType ↔ False) ∧
      (MMLnonT.nListOps = MMLnonT.nPType ↔ False) ∧ (MMLnonT.nLetDecs = MMLnonT.nPType ↔ False) ∧
      (MMLnonT.nLetDec = MMLnonT.nPType ↔ False) ∧ (MMLnonT.nFQV = MMLnonT.nPType ↔ False) ∧
      (MMLnonT.nFDecl = MMLnonT.nPType ↔ False) ∧ (MMLnonT.nEtyped = MMLnonT.nPType ↔ False) ∧
      (MMLnonT.nEtuple = MMLnonT.nPType ↔ False) ∧ (MMLnonT.nEseq = MMLnonT.nPType ↔ False) ∧
      (MMLnonT.nErel = MMLnonT.nPType ↔ False) ∧ (MMLnonT.nEmult = MMLnonT.nPType ↔ False) ∧
      (MMLnonT.nElogicOR = MMLnonT.nPType ↔ False) ∧ (MMLnonT.nElogicAND = MMLnonT.nPType ↔ False) ∧
      (MMLnonT.nEliteral = MMLnonT.nPType ↔ False) ∧ (MMLnonT.nElistop = MMLnonT.nPType ↔ False) ∧
      tail71
    let tail69 : Prop :=
      (MMLnonT.nFDecl = MMLnonT.nPapp ↔ False) ∧ (MMLnonT.nEtyped = MMLnonT.nPapp ↔ False) ∧
      (MMLnonT.nEtuple = MMLnonT.nPapp ↔ False) ∧ (MMLnonT.nEseq = MMLnonT.nPapp ↔ False) ∧
      (MMLnonT.nErel = MMLnonT.nPapp ↔ False) ∧ (MMLnonT.nEmult = MMLnonT.nPapp ↔ False) ∧
      (MMLnonT.nElogicOR = MMLnonT.nPapp ↔ False) ∧ (MMLnonT.nElogicAND = MMLnonT.nPapp ↔ False) ∧
      (MMLnonT.nEliteral = MMLnonT.nPapp ↔ False) ∧ (MMLnonT.nElistop = MMLnonT.nPapp ↔ False) ∧
      (MMLnonT.nElist2 = MMLnonT.nPapp ↔ False) ∧ (MMLnonT.nElist1 = MMLnonT.nPapp ↔ False) ∧
      (MMLnonT.nEhandle = MMLnonT.nPapp ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nPapp ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nPapp ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nPapp ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nPapp ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nPapp ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nPapp ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nPapp ↔ False) ∧
      (MMLnonT.nDtypeDecl = MMLnonT.nPapp ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nPapp ↔ False) ∧
      (MMLnonT.nDecls = MMLnonT.nPapp ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nPapp ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nPapp ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nPapp ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nPapp ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nPapp ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nPapp ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nPapp ↔ False) ∧
      (MMLnonT.nPType = MMLnonT.nPTbase ↔ False) ∧ (MMLnonT.nPType = MMLnonT.nPEsfx ↔ False) ∧
      (MMLnonT.nPType = MMLnonT.nPEs ↔ False) ∧ (MMLnonT.nPType = MMLnonT.nPE ↔ False) ∧
      (MMLnonT.nPType = MMLnonT.nPConApp ↔ False) ∧ (MMLnonT.nPType = MMLnonT.nOptionalSignatureAscription ↔ False) ∧
      (MMLnonT.nPType = MMLnonT.nOptTypEqn ↔ False) ∧ (MMLnonT.nPType = MMLnonT.nOpID ↔ False) ∧
      (MMLnonT.nPType = MMLnonT.nNonETopLevelDecs ↔ False) ∧ (MMLnonT.nPType = MMLnonT.nMultOps ↔ False) ∧
      (MMLnonT.nPType = MMLnonT.nModPath ↔ False) ∧ (MMLnonT.nPType = MMLnonT.nListOps ↔ False) ∧
      (MMLnonT.nPType = MMLnonT.nLetDecs ↔ False) ∧ (MMLnonT.nPType = MMLnonT.nLetDec ↔ False) ∧
      (MMLnonT.nPType = MMLnonT.nFQV ↔ False) ∧ (MMLnonT.nPType = MMLnonT.nFDecl ↔ False) ∧
      (MMLnonT.nPType = MMLnonT.nEtyped ↔ False) ∧ (MMLnonT.nPType = MMLnonT.nEtuple ↔ False) ∧
      (MMLnonT.nPType = MMLnonT.nEseq ↔ False) ∧ (MMLnonT.nPType = MMLnonT.nErel ↔ False) ∧
      tail70
    let tail68 : Prop :=
      (MMLnonT.nPapp = MMLnonT.nListOps ↔ False) ∧ (MMLnonT.nPapp = MMLnonT.nLetDecs ↔ False) ∧
      (MMLnonT.nPapp = MMLnonT.nLetDec ↔ False) ∧ (MMLnonT.nPapp = MMLnonT.nFQV ↔ False) ∧
      (MMLnonT.nPapp = MMLnonT.nFDecl ↔ False) ∧ (MMLnonT.nPapp = MMLnonT.nEtyped ↔ False) ∧
      (MMLnonT.nPapp = MMLnonT.nEtuple ↔ False) ∧ (MMLnonT.nPapp = MMLnonT.nEseq ↔ False) ∧
      (MMLnonT.nPapp = MMLnonT.nErel ↔ False) ∧ (MMLnonT.nPapp = MMLnonT.nEmult ↔ False) ∧
      (MMLnonT.nPapp = MMLnonT.nElogicOR ↔ False) ∧ (MMLnonT.nPapp = MMLnonT.nElogicAND ↔ False) ∧
      (MMLnonT.nPapp = MMLnonT.nEliteral ↔ False) ∧ (MMLnonT.nPapp = MMLnonT.nElistop ↔ False) ∧
      (MMLnonT.nPapp = MMLnonT.nElist2 ↔ False) ∧ (MMLnonT.nPapp = MMLnonT.nElist1 ↔ False) ∧
      (MMLnonT.nPapp = MMLnonT.nEhandle ↔ False) ∧ (MMLnonT.nPapp = MMLnonT.nEcomp ↔ False) ∧
      (MMLnonT.nPapp = MMLnonT.nEbefore ↔ False) ∧ (MMLnonT.nPapp = MMLnonT.nEbase ↔ False) ∧
      (MMLnonT.nPapp = MMLnonT.nEapp ↔ False) ∧ (MMLnonT.nPapp = MMLnonT.nEadd ↔ False) ∧
      (MMLnonT.nPapp = MMLnonT.nE ↔ False) ∧ (MMLnonT.nPapp = MMLnonT.nDtypeDecls ↔ False) ∧
      (MMLnonT.nPapp = MMLnonT.nDtypeDecl ↔ False) ∧ (MMLnonT.nPapp = MMLnonT.nDtypeCons ↔ False) ∧
      (MMLnonT.nPapp = MMLnonT.nDecls ↔ False) ∧ (MMLnonT.nPapp = MMLnonT.nDecl ↔ False) ∧
      (MMLnonT.nPapp = MMLnonT.nDconstructor ↔ False) ∧ (MMLnonT.nPapp = MMLnonT.nDType ↔ False) ∧
      (MMLnonT.nPapp = MMLnonT.nConstructorName ↔ False) ∧ (MMLnonT.nPapp = MMLnonT.nCompOps ↔ False) ∧
      (MMLnonT.nPapp = MMLnonT.nAndFDecls ↔ False) ∧ (MMLnonT.nPapp = MMLnonT.nAddOps ↔ False) ∧
      (MMLnonT.nPType = MMLnonT.nPapp ↔ False) ∧ (MMLnonT.nPTbase = MMLnonT.nPapp ↔ False) ∧
      (MMLnonT.nPEsfx = MMLnonT.nPapp ↔ False) ∧ (MMLnonT.nPEs = MMLnonT.nPapp ↔ False) ∧
      (MMLnonT.nPE = MMLnonT.nPapp ↔ False) ∧ (MMLnonT.nPConApp = MMLnonT.nPapp ↔ False) ∧
      (MMLnonT.nOptionalSignatureAscription = MMLnonT.nPapp ↔ False) ∧ (MMLnonT.nOptTypEqn = MMLnonT.nPapp ↔ False) ∧
      (MMLnonT.nOpID = MMLnonT.nPapp ↔ False) ∧ (MMLnonT.nNonETopLevelDecs = MMLnonT.nPapp ↔ False) ∧
      (MMLnonT.nMultOps = MMLnonT.nPapp ↔ False) ∧ (MMLnonT.nModPath = MMLnonT.nPapp ↔ False) ∧
      (MMLnonT.nListOps = MMLnonT.nPapp ↔ False) ∧ (MMLnonT.nLetDecs = MMLnonT.nPapp ↔ False) ∧
      (MMLnonT.nLetDec = MMLnonT.nPapp ↔ False) ∧ (MMLnonT.nFQV = MMLnonT.nPapp ↔ False) ∧
      tail69
    let tail67 : Prop :=
      (MMLnonT.nOpID = MMLnonT.nPas ↔ False) ∧ (MMLnonT.nNonETopLevelDecs = MMLnonT.nPas ↔ False) ∧
      (MMLnonT.nMultOps = MMLnonT.nPas ↔ False) ∧ (MMLnonT.nModPath = MMLnonT.nPas ↔ False) ∧
      (MMLnonT.nListOps = MMLnonT.nPas ↔ False) ∧ (MMLnonT.nLetDecs = MMLnonT.nPas ↔ False) ∧
      (MMLnonT.nLetDec = MMLnonT.nPas ↔ False) ∧ (MMLnonT.nFQV = MMLnonT.nPas ↔ False) ∧
      (MMLnonT.nFDecl = MMLnonT.nPas ↔ False) ∧ (MMLnonT.nEtyped = MMLnonT.nPas ↔ False) ∧
      (MMLnonT.nEtuple = MMLnonT.nPas ↔ False) ∧ (MMLnonT.nEseq = MMLnonT.nPas ↔ False) ∧
      (MMLnonT.nErel = MMLnonT.nPas ↔ False) ∧ (MMLnonT.nEmult = MMLnonT.nPas ↔ False) ∧
      (MMLnonT.nElogicOR = MMLnonT.nPas ↔ False) ∧ (MMLnonT.nElogicAND = MMLnonT.nPas ↔ False) ∧
      (MMLnonT.nEliteral = MMLnonT.nPas ↔ False) ∧ (MMLnonT.nElistop = MMLnonT.nPas ↔ False) ∧
      (MMLnonT.nElist2 = MMLnonT.nPas ↔ False) ∧ (MMLnonT.nElist1 = MMLnonT.nPas ↔ False) ∧
      (MMLnonT.nEhandle = MMLnonT.nPas ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nPas ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nPas ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nPas ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nPas ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nPas ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nPas ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nPas ↔ False) ∧
      (MMLnonT.nDtypeDecl = MMLnonT.nPas ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nPas ↔ False) ∧
      (MMLnonT.nDecls = MMLnonT.nPas ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nPas ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nPas ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nPas ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nPas ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nPas ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nPas ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nPas ↔ False) ∧
      (MMLnonT.nPapp = MMLnonT.nPType ↔ False) ∧ (MMLnonT.nPapp = MMLnonT.nPTbase ↔ False) ∧
      (MMLnonT.nPapp = MMLnonT.nPEsfx ↔ False) ∧ (MMLnonT.nPapp = MMLnonT.nPEs ↔ False) ∧
      (MMLnonT.nPapp = MMLnonT.nPE ↔ False) ∧ (MMLnonT.nPapp = MMLnonT.nPConApp ↔ False) ∧
      (MMLnonT.nPapp = MMLnonT.nOptionalSignatureAscription ↔ False) ∧ (MMLnonT.nPapp = MMLnonT.nOptTypEqn ↔ False) ∧
      (MMLnonT.nPapp = MMLnonT.nOpID ↔ False) ∧ (MMLnonT.nPapp = MMLnonT.nNonETopLevelDecs ↔ False) ∧
      (MMLnonT.nPapp = MMLnonT.nMultOps ↔ False) ∧ (MMLnonT.nPapp = MMLnonT.nModPath ↔ False) ∧
      tail68
    let tail66 : Prop :=
      (MMLnonT.nPas = MMLnonT.nPConApp ↔ False) ∧ (MMLnonT.nPas = MMLnonT.nOptionalSignatureAscription ↔ False) ∧
      (MMLnonT.nPas = MMLnonT.nOptTypEqn ↔ False) ∧ (MMLnonT.nPas = MMLnonT.nOpID ↔ False) ∧
      (MMLnonT.nPas = MMLnonT.nNonETopLevelDecs ↔ False) ∧ (MMLnonT.nPas = MMLnonT.nMultOps ↔ False) ∧
      (MMLnonT.nPas = MMLnonT.nModPath ↔ False) ∧ (MMLnonT.nPas = MMLnonT.nListOps ↔ False) ∧
      (MMLnonT.nPas = MMLnonT.nLetDecs ↔ False) ∧ (MMLnonT.nPas = MMLnonT.nLetDec ↔ False) ∧
      (MMLnonT.nPas = MMLnonT.nFQV ↔ False) ∧ (MMLnonT.nPas = MMLnonT.nFDecl ↔ False) ∧
      (MMLnonT.nPas = MMLnonT.nEtyped ↔ False) ∧ (MMLnonT.nPas = MMLnonT.nEtuple ↔ False) ∧
      (MMLnonT.nPas = MMLnonT.nEseq ↔ False) ∧ (MMLnonT.nPas = MMLnonT.nErel ↔ False) ∧
      (MMLnonT.nPas = MMLnonT.nEmult ↔ False) ∧ (MMLnonT.nPas = MMLnonT.nElogicOR ↔ False) ∧
      (MMLnonT.nPas = MMLnonT.nElogicAND ↔ False) ∧ (MMLnonT.nPas = MMLnonT.nEliteral ↔ False) ∧
      (MMLnonT.nPas = MMLnonT.nElistop ↔ False) ∧ (MMLnonT.nPas = MMLnonT.nElist2 ↔ False) ∧
      (MMLnonT.nPas = MMLnonT.nElist1 ↔ False) ∧ (MMLnonT.nPas = MMLnonT.nEhandle ↔ False) ∧
      (MMLnonT.nPas = MMLnonT.nEcomp ↔ False) ∧ (MMLnonT.nPas = MMLnonT.nEbefore ↔ False) ∧
      (MMLnonT.nPas = MMLnonT.nEbase ↔ False) ∧ (MMLnonT.nPas = MMLnonT.nEapp ↔ False) ∧
      (MMLnonT.nPas = MMLnonT.nEadd ↔ False) ∧ (MMLnonT.nPas = MMLnonT.nE ↔ False) ∧
      (MMLnonT.nPas = MMLnonT.nDtypeDecls ↔ False) ∧ (MMLnonT.nPas = MMLnonT.nDtypeDecl ↔ False) ∧
      (MMLnonT.nPas = MMLnonT.nDtypeCons ↔ False) ∧ (MMLnonT.nPas = MMLnonT.nDecls ↔ False) ∧
      (MMLnonT.nPas = MMLnonT.nDecl ↔ False) ∧ (MMLnonT.nPas = MMLnonT.nDconstructor ↔ False) ∧
      (MMLnonT.nPas = MMLnonT.nDType ↔ False) ∧ (MMLnonT.nPas = MMLnonT.nConstructorName ↔ False) ∧
      (MMLnonT.nPas = MMLnonT.nCompOps ↔ False) ∧ (MMLnonT.nPas = MMLnonT.nAndFDecls ↔ False) ∧
      (MMLnonT.nPas = MMLnonT.nAddOps ↔ False) ∧ (MMLnonT.nPapp = MMLnonT.nPas ↔ False) ∧
      (MMLnonT.nPType = MMLnonT.nPas ↔ False) ∧ (MMLnonT.nPTbase = MMLnonT.nPas ↔ False) ∧
      (MMLnonT.nPEsfx = MMLnonT.nPas ↔ False) ∧ (MMLnonT.nPEs = MMLnonT.nPas ↔ False) ∧
      (MMLnonT.nPE = MMLnonT.nPas ↔ False) ∧ (MMLnonT.nPConApp = MMLnonT.nPas ↔ False) ∧
      (MMLnonT.nOptionalSignatureAscription = MMLnonT.nPas ↔ False) ∧ (MMLnonT.nOptTypEqn = MMLnonT.nPas ↔ False) ∧
      tail67
    let tail65 : Prop :=
      (MMLnonT.nPEsfx = MMLnonT.nPattern ↔ False) ∧ (MMLnonT.nPEs = MMLnonT.nPattern ↔ False) ∧
      (MMLnonT.nPE = MMLnonT.nPattern ↔ False) ∧ (MMLnonT.nPConApp = MMLnonT.nPattern ↔ False) ∧
      (MMLnonT.nOptionalSignatureAscription = MMLnonT.nPattern ↔ False) ∧ (MMLnonT.nOptTypEqn = MMLnonT.nPattern ↔ False) ∧
      (MMLnonT.nOpID = MMLnonT.nPattern ↔ False) ∧ (MMLnonT.nNonETopLevelDecs = MMLnonT.nPattern ↔ False) ∧
      (MMLnonT.nMultOps = MMLnonT.nPattern ↔ False) ∧ (MMLnonT.nModPath = MMLnonT.nPattern ↔ False) ∧
      (MMLnonT.nListOps = MMLnonT.nPattern ↔ False) ∧ (MMLnonT.nLetDecs = MMLnonT.nPattern ↔ False) ∧
      (MMLnonT.nLetDec = MMLnonT.nPattern ↔ False) ∧ (MMLnonT.nFQV = MMLnonT.nPattern ↔ False) ∧
      (MMLnonT.nFDecl = MMLnonT.nPattern ↔ False) ∧ (MMLnonT.nEtyped = MMLnonT.nPattern ↔ False) ∧
      (MMLnonT.nEtuple = MMLnonT.nPattern ↔ False) ∧ (MMLnonT.nEseq = MMLnonT.nPattern ↔ False) ∧
      (MMLnonT.nErel = MMLnonT.nPattern ↔ False) ∧ (MMLnonT.nEmult = MMLnonT.nPattern ↔ False) ∧
      (MMLnonT.nElogicOR = MMLnonT.nPattern ↔ False) ∧ (MMLnonT.nElogicAND = MMLnonT.nPattern ↔ False) ∧
      (MMLnonT.nEliteral = MMLnonT.nPattern ↔ False) ∧ (MMLnonT.nElistop = MMLnonT.nPattern ↔ False) ∧
      (MMLnonT.nElist2 = MMLnonT.nPattern ↔ False) ∧ (MMLnonT.nElist1 = MMLnonT.nPattern ↔ False) ∧
      (MMLnonT.nEhandle = MMLnonT.nPattern ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nPattern ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nPattern ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nPattern ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nPattern ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nPattern ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nPattern ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nPattern ↔ False) ∧
      (MMLnonT.nDtypeDecl = MMLnonT.nPattern ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nPattern ↔ False) ∧
      (MMLnonT.nDecls = MMLnonT.nPattern ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nPattern ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nPattern ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nPattern ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nPattern ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nPattern ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nPattern ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nPattern ↔ False) ∧
      (MMLnonT.nPas = MMLnonT.nPapp ↔ False) ∧ (MMLnonT.nPas = MMLnonT.nPType ↔ False) ∧
      (MMLnonT.nPas = MMLnonT.nPTbase ↔ False) ∧ (MMLnonT.nPas = MMLnonT.nPEsfx ↔ False) ∧
      (MMLnonT.nPas = MMLnonT.nPEs ↔ False) ∧ (MMLnonT.nPas = MMLnonT.nPE ↔ False) ∧
      tail66
    let tail64 : Prop :=
      (MMLnonT.nPattern = MMLnonT.nPType ↔ False) ∧ (MMLnonT.nPattern = MMLnonT.nPTbase ↔ False) ∧
      (MMLnonT.nPattern = MMLnonT.nPEsfx ↔ False) ∧ (MMLnonT.nPattern = MMLnonT.nPEs ↔ False) ∧
      (MMLnonT.nPattern = MMLnonT.nPE ↔ False) ∧ (MMLnonT.nPattern = MMLnonT.nPConApp ↔ False) ∧
      (MMLnonT.nPattern = MMLnonT.nOptionalSignatureAscription ↔ False) ∧ (MMLnonT.nPattern = MMLnonT.nOptTypEqn ↔ False) ∧
      (MMLnonT.nPattern = MMLnonT.nOpID ↔ False) ∧ (MMLnonT.nPattern = MMLnonT.nNonETopLevelDecs ↔ False) ∧
      (MMLnonT.nPattern = MMLnonT.nMultOps ↔ False) ∧ (MMLnonT.nPattern = MMLnonT.nModPath ↔ False) ∧
      (MMLnonT.nPattern = MMLnonT.nListOps ↔ False) ∧ (MMLnonT.nPattern = MMLnonT.nLetDecs ↔ False) ∧
      (MMLnonT.nPattern = MMLnonT.nLetDec ↔ False) ∧ (MMLnonT.nPattern = MMLnonT.nFQV ↔ False) ∧
      (MMLnonT.nPattern = MMLnonT.nFDecl ↔ False) ∧ (MMLnonT.nPattern = MMLnonT.nEtyped ↔ False) ∧
      (MMLnonT.nPattern = MMLnonT.nEtuple ↔ False) ∧ (MMLnonT.nPattern = MMLnonT.nEseq ↔ False) ∧
      (MMLnonT.nPattern = MMLnonT.nErel ↔ False) ∧ (MMLnonT.nPattern = MMLnonT.nEmult ↔ False) ∧
      (MMLnonT.nPattern = MMLnonT.nElogicOR ↔ False) ∧ (MMLnonT.nPattern = MMLnonT.nElogicAND ↔ False) ∧
      (MMLnonT.nPattern = MMLnonT.nEliteral ↔ False) ∧ (MMLnonT.nPattern = MMLnonT.nElistop ↔ False) ∧
      (MMLnonT.nPattern = MMLnonT.nElist2 ↔ False) ∧ (MMLnonT.nPattern = MMLnonT.nElist1 ↔ False) ∧
      (MMLnonT.nPattern = MMLnonT.nEhandle ↔ False) ∧ (MMLnonT.nPattern = MMLnonT.nEcomp ↔ False) ∧
      (MMLnonT.nPattern = MMLnonT.nEbefore ↔ False) ∧ (MMLnonT.nPattern = MMLnonT.nEbase ↔ False) ∧
      (MMLnonT.nPattern = MMLnonT.nEapp ↔ False) ∧ (MMLnonT.nPattern = MMLnonT.nEadd ↔ False) ∧
      (MMLnonT.nPattern = MMLnonT.nE ↔ False) ∧ (MMLnonT.nPattern = MMLnonT.nDtypeDecls ↔ False) ∧
      (MMLnonT.nPattern = MMLnonT.nDtypeDecl ↔ False) ∧ (MMLnonT.nPattern = MMLnonT.nDtypeCons ↔ False) ∧
      (MMLnonT.nPattern = MMLnonT.nDecls ↔ False) ∧ (MMLnonT.nPattern = MMLnonT.nDecl ↔ False) ∧
      (MMLnonT.nPattern = MMLnonT.nDconstructor ↔ False) ∧ (MMLnonT.nPattern = MMLnonT.nDType ↔ False) ∧
      (MMLnonT.nPattern = MMLnonT.nConstructorName ↔ False) ∧ (MMLnonT.nPattern = MMLnonT.nCompOps ↔ False) ∧
      (MMLnonT.nPattern = MMLnonT.nAndFDecls ↔ False) ∧ (MMLnonT.nPattern = MMLnonT.nAddOps ↔ False) ∧
      (MMLnonT.nPas = MMLnonT.nPattern ↔ False) ∧ (MMLnonT.nPapp = MMLnonT.nPattern ↔ False) ∧
      (MMLnonT.nPType = MMLnonT.nPattern ↔ False) ∧ (MMLnonT.nPTbase = MMLnonT.nPattern ↔ False) ∧
      tail65
    let tail63 : Prop :=
      (MMLnonT.nPas = MMLnonT.nPatternList ↔ False) ∧ (MMLnonT.nPapp = MMLnonT.nPatternList ↔ False) ∧
      (MMLnonT.nPType = MMLnonT.nPatternList ↔ False) ∧ (MMLnonT.nPTbase = MMLnonT.nPatternList ↔ False) ∧
      (MMLnonT.nPEsfx = MMLnonT.nPatternList ↔ False) ∧ (MMLnonT.nPEs = MMLnonT.nPatternList ↔ False) ∧
      (MMLnonT.nPE = MMLnonT.nPatternList ↔ False) ∧ (MMLnonT.nPConApp = MMLnonT.nPatternList ↔ False) ∧
      (MMLnonT.nOptionalSignatureAscription = MMLnonT.nPatternList ↔ False) ∧ (MMLnonT.nOptTypEqn = MMLnonT.nPatternList ↔ False) ∧
      (MMLnonT.nOpID = MMLnonT.nPatternList ↔ False) ∧ (MMLnonT.nNonETopLevelDecs = MMLnonT.nPatternList ↔ False) ∧
      (MMLnonT.nMultOps = MMLnonT.nPatternList ↔ False) ∧ (MMLnonT.nModPath = MMLnonT.nPatternList ↔ False) ∧
      (MMLnonT.nListOps = MMLnonT.nPatternList ↔ False) ∧ (MMLnonT.nLetDecs = MMLnonT.nPatternList ↔ False) ∧
      (MMLnonT.nLetDec = MMLnonT.nPatternList ↔ False) ∧ (MMLnonT.nFQV = MMLnonT.nPatternList ↔ False) ∧
      (MMLnonT.nFDecl = MMLnonT.nPatternList ↔ False) ∧ (MMLnonT.nEtyped = MMLnonT.nPatternList ↔ False) ∧
      (MMLnonT.nEtuple = MMLnonT.nPatternList ↔ False) ∧ (MMLnonT.nEseq = MMLnonT.nPatternList ↔ False) ∧
      (MMLnonT.nErel = MMLnonT.nPatternList ↔ False) ∧ (MMLnonT.nEmult = MMLnonT.nPatternList ↔ False) ∧
      (MMLnonT.nElogicOR = MMLnonT.nPatternList ↔ False) ∧ (MMLnonT.nElogicAND = MMLnonT.nPatternList ↔ False) ∧
      (MMLnonT.nEliteral = MMLnonT.nPatternList ↔ False) ∧ (MMLnonT.nElistop = MMLnonT.nPatternList ↔ False) ∧
      (MMLnonT.nElist2 = MMLnonT.nPatternList ↔ False) ∧ (MMLnonT.nElist1 = MMLnonT.nPatternList ↔ False) ∧
      (MMLnonT.nEhandle = MMLnonT.nPatternList ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nPatternList ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nPatternList ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nPatternList ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nPatternList ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nPatternList ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nPatternList ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nPatternList ↔ False) ∧
      (MMLnonT.nDtypeDecl = MMLnonT.nPatternList ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nPatternList ↔ False) ∧
      (MMLnonT.nDecls = MMLnonT.nPatternList ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nPatternList ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nPatternList ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nPatternList ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nPatternList ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nPatternList ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nPatternList ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nPatternList ↔ False) ∧
      (MMLnonT.nPattern = MMLnonT.nPas ↔ False) ∧ (MMLnonT.nPattern = MMLnonT.nPapp ↔ False) ∧
      tail64
    let tail62 : Prop :=
      (MMLnonT.nPatternList = MMLnonT.nPattern ↔ False) ∧ (MMLnonT.nPatternList = MMLnonT.nPas ↔ False) ∧
      (MMLnonT.nPatternList = MMLnonT.nPapp ↔ False) ∧ (MMLnonT.nPatternList = MMLnonT.nPType ↔ False) ∧
      (MMLnonT.nPatternList = MMLnonT.nPTbase ↔ False) ∧ (MMLnonT.nPatternList = MMLnonT.nPEsfx ↔ False) ∧
      (MMLnonT.nPatternList = MMLnonT.nPEs ↔ False) ∧ (MMLnonT.nPatternList = MMLnonT.nPE ↔ False) ∧
      (MMLnonT.nPatternList = MMLnonT.nPConApp ↔ False) ∧ (MMLnonT.nPatternList = MMLnonT.nOptionalSignatureAscription ↔ False) ∧
      (MMLnonT.nPatternList = MMLnonT.nOptTypEqn ↔ False) ∧ (MMLnonT.nPatternList = MMLnonT.nOpID ↔ False) ∧
      (MMLnonT.nPatternList = MMLnonT.nNonETopLevelDecs ↔ False) ∧ (MMLnonT.nPatternList = MMLnonT.nMultOps ↔ False) ∧
      (MMLnonT.nPatternList = MMLnonT.nModPath ↔ False) ∧ (MMLnonT.nPatternList = MMLnonT.nListOps ↔ False) ∧
      (MMLnonT.nPatternList = MMLnonT.nLetDecs ↔ False) ∧ (MMLnonT.nPatternList = MMLnonT.nLetDec ↔ False) ∧
      (MMLnonT.nPatternList = MMLnonT.nFQV ↔ False) ∧ (MMLnonT.nPatternList = MMLnonT.nFDecl ↔ False) ∧
      (MMLnonT.nPatternList = MMLnonT.nEtyped ↔ False) ∧ (MMLnonT.nPatternList = MMLnonT.nEtuple ↔ False) ∧
      (MMLnonT.nPatternList = MMLnonT.nEseq ↔ False) ∧ (MMLnonT.nPatternList = MMLnonT.nErel ↔ False) ∧
      (MMLnonT.nPatternList = MMLnonT.nEmult ↔ False) ∧ (MMLnonT.nPatternList = MMLnonT.nElogicOR ↔ False) ∧
      (MMLnonT.nPatternList = MMLnonT.nElogicAND ↔ False) ∧ (MMLnonT.nPatternList = MMLnonT.nEliteral ↔ False) ∧
      (MMLnonT.nPatternList = MMLnonT.nElistop ↔ False) ∧ (MMLnonT.nPatternList = MMLnonT.nElist2 ↔ False) ∧
      (MMLnonT.nPatternList = MMLnonT.nElist1 ↔ False) ∧ (MMLnonT.nPatternList = MMLnonT.nEhandle ↔ False) ∧
      (MMLnonT.nPatternList = MMLnonT.nEcomp ↔ False) ∧ (MMLnonT.nPatternList = MMLnonT.nEbefore ↔ False) ∧
      (MMLnonT.nPatternList = MMLnonT.nEbase ↔ False) ∧ (MMLnonT.nPatternList = MMLnonT.nEapp ↔ False) ∧
      (MMLnonT.nPatternList = MMLnonT.nEadd ↔ False) ∧ (MMLnonT.nPatternList = MMLnonT.nE ↔ False) ∧
      (MMLnonT.nPatternList = MMLnonT.nDtypeDecls ↔ False) ∧ (MMLnonT.nPatternList = MMLnonT.nDtypeDecl ↔ False) ∧
      (MMLnonT.nPatternList = MMLnonT.nDtypeCons ↔ False) ∧ (MMLnonT.nPatternList = MMLnonT.nDecls ↔ False) ∧
      (MMLnonT.nPatternList = MMLnonT.nDecl ↔ False) ∧ (MMLnonT.nPatternList = MMLnonT.nDconstructor ↔ False) ∧
      (MMLnonT.nPatternList = MMLnonT.nDType ↔ False) ∧ (MMLnonT.nPatternList = MMLnonT.nConstructorName ↔ False) ∧
      (MMLnonT.nPatternList = MMLnonT.nCompOps ↔ False) ∧ (MMLnonT.nPatternList = MMLnonT.nAndFDecls ↔ False) ∧
      (MMLnonT.nPatternList = MMLnonT.nAddOps ↔ False) ∧ (MMLnonT.nPattern = MMLnonT.nPatternList ↔ False) ∧
      tail63
    let tail61 : Prop :=
      (MMLnonT.nPatternList = MMLnonT.nPbase ↔ False) ∧ (MMLnonT.nPattern = MMLnonT.nPbase ↔ False) ∧
      (MMLnonT.nPas = MMLnonT.nPbase ↔ False) ∧ (MMLnonT.nPapp = MMLnonT.nPbase ↔ False) ∧
      (MMLnonT.nPType = MMLnonT.nPbase ↔ False) ∧ (MMLnonT.nPTbase = MMLnonT.nPbase ↔ False) ∧
      (MMLnonT.nPEsfx = MMLnonT.nPbase ↔ False) ∧ (MMLnonT.nPEs = MMLnonT.nPbase ↔ False) ∧
      (MMLnonT.nPE = MMLnonT.nPbase ↔ False) ∧ (MMLnonT.nPConApp = MMLnonT.nPbase ↔ False) ∧
      (MMLnonT.nOptionalSignatureAscription = MMLnonT.nPbase ↔ False) ∧ (MMLnonT.nOptTypEqn = MMLnonT.nPbase ↔ False) ∧
      (MMLnonT.nOpID = MMLnonT.nPbase ↔ False) ∧ (MMLnonT.nNonETopLevelDecs = MMLnonT.nPbase ↔ False) ∧
      (MMLnonT.nMultOps = MMLnonT.nPbase ↔ False) ∧ (MMLnonT.nModPath = MMLnonT.nPbase ↔ False) ∧
      (MMLnonT.nListOps = MMLnonT.nPbase ↔ False) ∧ (MMLnonT.nLetDecs = MMLnonT.nPbase ↔ False) ∧
      (MMLnonT.nLetDec = MMLnonT.nPbase ↔ False) ∧ (MMLnonT.nFQV = MMLnonT.nPbase ↔ False) ∧
      (MMLnonT.nFDecl = MMLnonT.nPbase ↔ False) ∧ (MMLnonT.nEtyped = MMLnonT.nPbase ↔ False) ∧
      (MMLnonT.nEtuple = MMLnonT.nPbase ↔ False) ∧ (MMLnonT.nEseq = MMLnonT.nPbase ↔ False) ∧
      (MMLnonT.nErel = MMLnonT.nPbase ↔ False) ∧ (MMLnonT.nEmult = MMLnonT.nPbase ↔ False) ∧
      (MMLnonT.nElogicOR = MMLnonT.nPbase ↔ False) ∧ (MMLnonT.nElogicAND = MMLnonT.nPbase ↔ False) ∧
      (MMLnonT.nEliteral = MMLnonT.nPbase ↔ False) ∧ (MMLnonT.nElistop = MMLnonT.nPbase ↔ False) ∧
      (MMLnonT.nElist2 = MMLnonT.nPbase ↔ False) ∧ (MMLnonT.nElist1 = MMLnonT.nPbase ↔ False) ∧
      (MMLnonT.nEhandle = MMLnonT.nPbase ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nPbase ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nPbase ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nPbase ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nPbase ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nPbase ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nPbase ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nPbase ↔ False) ∧
      (MMLnonT.nDtypeDecl = MMLnonT.nPbase ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nPbase ↔ False) ∧
      (MMLnonT.nDecls = MMLnonT.nPbase ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nPbase ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nPbase ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nPbase ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nPbase ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nPbase ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nPbase ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nPbase ↔ False) ∧
      tail62
    let tail60 : Prop :=
      (MMLnonT.nPbase = MMLnonT.nPatternList ↔ False) ∧ (MMLnonT.nPbase = MMLnonT.nPattern ↔ False) ∧
      (MMLnonT.nPbase = MMLnonT.nPas ↔ False) ∧ (MMLnonT.nPbase = MMLnonT.nPapp ↔ False) ∧
      (MMLnonT.nPbase = MMLnonT.nPType ↔ False) ∧ (MMLnonT.nPbase = MMLnonT.nPTbase ↔ False) ∧
      (MMLnonT.nPbase = MMLnonT.nPEsfx ↔ False) ∧ (MMLnonT.nPbase = MMLnonT.nPEs ↔ False) ∧
      (MMLnonT.nPbase = MMLnonT.nPE ↔ False) ∧ (MMLnonT.nPbase = MMLnonT.nPConApp ↔ False) ∧
      (MMLnonT.nPbase = MMLnonT.nOptionalSignatureAscription ↔ False) ∧ (MMLnonT.nPbase = MMLnonT.nOptTypEqn ↔ False) ∧
      (MMLnonT.nPbase = MMLnonT.nOpID ↔ False) ∧ (MMLnonT.nPbase = MMLnonT.nNonETopLevelDecs ↔ False) ∧
      (MMLnonT.nPbase = MMLnonT.nMultOps ↔ False) ∧ (MMLnonT.nPbase = MMLnonT.nModPath ↔ False) ∧
      (MMLnonT.nPbase = MMLnonT.nListOps ↔ False) ∧ (MMLnonT.nPbase = MMLnonT.nLetDecs ↔ False) ∧
      (MMLnonT.nPbase = MMLnonT.nLetDec ↔ False) ∧ (MMLnonT.nPbase = MMLnonT.nFQV ↔ False) ∧
      (MMLnonT.nPbase = MMLnonT.nFDecl ↔ False) ∧ (MMLnonT.nPbase = MMLnonT.nEtyped ↔ False) ∧
      (MMLnonT.nPbase = MMLnonT.nEtuple ↔ False) ∧ (MMLnonT.nPbase = MMLnonT.nEseq ↔ False) ∧
      (MMLnonT.nPbase = MMLnonT.nErel ↔ False) ∧ (MMLnonT.nPbase = MMLnonT.nEmult ↔ False) ∧
      (MMLnonT.nPbase = MMLnonT.nElogicOR ↔ False) ∧ (MMLnonT.nPbase = MMLnonT.nElogicAND ↔ False) ∧
      (MMLnonT.nPbase = MMLnonT.nEliteral ↔ False) ∧ (MMLnonT.nPbase = MMLnonT.nElistop ↔ False) ∧
      (MMLnonT.nPbase = MMLnonT.nElist2 ↔ False) ∧ (MMLnonT.nPbase = MMLnonT.nElist1 ↔ False) ∧
      (MMLnonT.nPbase = MMLnonT.nEhandle ↔ False) ∧ (MMLnonT.nPbase = MMLnonT.nEcomp ↔ False) ∧
      (MMLnonT.nPbase = MMLnonT.nEbefore ↔ False) ∧ (MMLnonT.nPbase = MMLnonT.nEbase ↔ False) ∧
      (MMLnonT.nPbase = MMLnonT.nEapp ↔ False) ∧ (MMLnonT.nPbase = MMLnonT.nEadd ↔ False) ∧
      (MMLnonT.nPbase = MMLnonT.nE ↔ False) ∧ (MMLnonT.nPbase = MMLnonT.nDtypeDecls ↔ False) ∧
      (MMLnonT.nPbase = MMLnonT.nDtypeDecl ↔ False) ∧ (MMLnonT.nPbase = MMLnonT.nDtypeCons ↔ False) ∧
      (MMLnonT.nPbase = MMLnonT.nDecls ↔ False) ∧ (MMLnonT.nPbase = MMLnonT.nDecl ↔ False) ∧
      (MMLnonT.nPbase = MMLnonT.nDconstructor ↔ False) ∧ (MMLnonT.nPbase = MMLnonT.nDType ↔ False) ∧
      (MMLnonT.nPbase = MMLnonT.nConstructorName ↔ False) ∧ (MMLnonT.nPbase = MMLnonT.nCompOps ↔ False) ∧
      (MMLnonT.nPbase = MMLnonT.nAndFDecls ↔ False) ∧ (MMLnonT.nPbase = MMLnonT.nAddOps ↔ False) ∧
      tail61
    let tail59 : Prop :=
      (MMLnonT.nPatternList = MMLnonT.nPbaseList1 ↔ False) ∧ (MMLnonT.nPattern = MMLnonT.nPbaseList1 ↔ False) ∧
      (MMLnonT.nPas = MMLnonT.nPbaseList1 ↔ False) ∧ (MMLnonT.nPapp = MMLnonT.nPbaseList1 ↔ False) ∧
      (MMLnonT.nPType = MMLnonT.nPbaseList1 ↔ False) ∧ (MMLnonT.nPTbase = MMLnonT.nPbaseList1 ↔ False) ∧
      (MMLnonT.nPEsfx = MMLnonT.nPbaseList1 ↔ False) ∧ (MMLnonT.nPEs = MMLnonT.nPbaseList1 ↔ False) ∧
      (MMLnonT.nPE = MMLnonT.nPbaseList1 ↔ False) ∧ (MMLnonT.nPConApp = MMLnonT.nPbaseList1 ↔ False) ∧
      (MMLnonT.nOptionalSignatureAscription = MMLnonT.nPbaseList1 ↔ False) ∧ (MMLnonT.nOptTypEqn = MMLnonT.nPbaseList1 ↔ False) ∧
      (MMLnonT.nOpID = MMLnonT.nPbaseList1 ↔ False) ∧ (MMLnonT.nNonETopLevelDecs = MMLnonT.nPbaseList1 ↔ False) ∧
      (MMLnonT.nMultOps = MMLnonT.nPbaseList1 ↔ False) ∧ (MMLnonT.nModPath = MMLnonT.nPbaseList1 ↔ False) ∧
      (MMLnonT.nListOps = MMLnonT.nPbaseList1 ↔ False) ∧ (MMLnonT.nLetDecs = MMLnonT.nPbaseList1 ↔ False) ∧
      (MMLnonT.nLetDec = MMLnonT.nPbaseList1 ↔ False) ∧ (MMLnonT.nFQV = MMLnonT.nPbaseList1 ↔ False) ∧
      (MMLnonT.nFDecl = MMLnonT.nPbaseList1 ↔ False) ∧ (MMLnonT.nEtyped = MMLnonT.nPbaseList1 ↔ False) ∧
      (MMLnonT.nEtuple = MMLnonT.nPbaseList1 ↔ False) ∧ (MMLnonT.nEseq = MMLnonT.nPbaseList1 ↔ False) ∧
      (MMLnonT.nErel = MMLnonT.nPbaseList1 ↔ False) ∧ (MMLnonT.nEmult = MMLnonT.nPbaseList1 ↔ False) ∧
      (MMLnonT.nElogicOR = MMLnonT.nPbaseList1 ↔ False) ∧ (MMLnonT.nElogicAND = MMLnonT.nPbaseList1 ↔ False) ∧
      (MMLnonT.nEliteral = MMLnonT.nPbaseList1 ↔ False) ∧ (MMLnonT.nElistop = MMLnonT.nPbaseList1 ↔ False) ∧
      (MMLnonT.nElist2 = MMLnonT.nPbaseList1 ↔ False) ∧ (MMLnonT.nElist1 = MMLnonT.nPbaseList1 ↔ False) ∧
      (MMLnonT.nEhandle = MMLnonT.nPbaseList1 ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nPbaseList1 ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nPbaseList1 ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nPbaseList1 ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nPbaseList1 ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nPbaseList1 ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nPbaseList1 ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nPbaseList1 ↔ False) ∧
      (MMLnonT.nDtypeDecl = MMLnonT.nPbaseList1 ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nPbaseList1 ↔ False) ∧
      (MMLnonT.nDecls = MMLnonT.nPbaseList1 ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nPbaseList1 ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nPbaseList1 ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nPbaseList1 ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nPbaseList1 ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nPbaseList1 ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nPbaseList1 ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nPbaseList1 ↔ False) ∧
      tail60
    let tail58 : Prop :=
      (MMLnonT.nPbaseList1 = MMLnonT.nPattern ↔ False) ∧ (MMLnonT.nPbaseList1 = MMLnonT.nPas ↔ False) ∧
      (MMLnonT.nPbaseList1 = MMLnonT.nPapp ↔ False) ∧ (MMLnonT.nPbaseList1 = MMLnonT.nPType ↔ False) ∧
      (MMLnonT.nPbaseList1 = MMLnonT.nPTbase ↔ False) ∧ (MMLnonT.nPbaseList1 = MMLnonT.nPEsfx ↔ False) ∧
      (MMLnonT.nPbaseList1 = MMLnonT.nPEs ↔ False) ∧ (MMLnonT.nPbaseList1 = MMLnonT.nPE ↔ False) ∧
      (MMLnonT.nPbaseList1 = MMLnonT.nPConApp ↔ False) ∧ (MMLnonT.nPbaseList1 = MMLnonT.nOptionalSignatureAscription ↔ False) ∧
      (MMLnonT.nPbaseList1 = MMLnonT.nOptTypEqn ↔ False) ∧ (MMLnonT.nPbaseList1 = MMLnonT.nOpID ↔ False) ∧
      (MMLnonT.nPbaseList1 = MMLnonT.nNonETopLevelDecs ↔ False) ∧ (MMLnonT.nPbaseList1 = MMLnonT.nMultOps ↔ False) ∧
      (MMLnonT.nPbaseList1 = MMLnonT.nModPath ↔ False) ∧ (MMLnonT.nPbaseList1 = MMLnonT.nListOps ↔ False) ∧
      (MMLnonT.nPbaseList1 = MMLnonT.nLetDecs ↔ False) ∧ (MMLnonT.nPbaseList1 = MMLnonT.nLetDec ↔ False) ∧
      (MMLnonT.nPbaseList1 = MMLnonT.nFQV ↔ False) ∧ (MMLnonT.nPbaseList1 = MMLnonT.nFDecl ↔ False) ∧
      (MMLnonT.nPbaseList1 = MMLnonT.nEtyped ↔ False) ∧ (MMLnonT.nPbaseList1 = MMLnonT.nEtuple ↔ False) ∧
      (MMLnonT.nPbaseList1 = MMLnonT.nEseq ↔ False) ∧ (MMLnonT.nPbaseList1 = MMLnonT.nErel ↔ False) ∧
      (MMLnonT.nPbaseList1 = MMLnonT.nEmult ↔ False) ∧ (MMLnonT.nPbaseList1 = MMLnonT.nElogicOR ↔ False) ∧
      (MMLnonT.nPbaseList1 = MMLnonT.nElogicAND ↔ False) ∧ (MMLnonT.nPbaseList1 = MMLnonT.nEliteral ↔ False) ∧
      (MMLnonT.nPbaseList1 = MMLnonT.nElistop ↔ False) ∧ (MMLnonT.nPbaseList1 = MMLnonT.nElist2 ↔ False) ∧
      (MMLnonT.nPbaseList1 = MMLnonT.nElist1 ↔ False) ∧ (MMLnonT.nPbaseList1 = MMLnonT.nEhandle ↔ False) ∧
      (MMLnonT.nPbaseList1 = MMLnonT.nEcomp ↔ False) ∧ (MMLnonT.nPbaseList1 = MMLnonT.nEbefore ↔ False) ∧
      (MMLnonT.nPbaseList1 = MMLnonT.nEbase ↔ False) ∧ (MMLnonT.nPbaseList1 = MMLnonT.nEapp ↔ False) ∧
      (MMLnonT.nPbaseList1 = MMLnonT.nEadd ↔ False) ∧ (MMLnonT.nPbaseList1 = MMLnonT.nE ↔ False) ∧
      (MMLnonT.nPbaseList1 = MMLnonT.nDtypeDecls ↔ False) ∧ (MMLnonT.nPbaseList1 = MMLnonT.nDtypeDecl ↔ False) ∧
      (MMLnonT.nPbaseList1 = MMLnonT.nDtypeCons ↔ False) ∧ (MMLnonT.nPbaseList1 = MMLnonT.nDecls ↔ False) ∧
      (MMLnonT.nPbaseList1 = MMLnonT.nDecl ↔ False) ∧ (MMLnonT.nPbaseList1 = MMLnonT.nDconstructor ↔ False) ∧
      (MMLnonT.nPbaseList1 = MMLnonT.nDType ↔ False) ∧ (MMLnonT.nPbaseList1 = MMLnonT.nConstructorName ↔ False) ∧
      (MMLnonT.nPbaseList1 = MMLnonT.nCompOps ↔ False) ∧ (MMLnonT.nPbaseList1 = MMLnonT.nAndFDecls ↔ False) ∧
      (MMLnonT.nPbaseList1 = MMLnonT.nAddOps ↔ False) ∧ (MMLnonT.nPbase = MMLnonT.nPbaseList1 ↔ False) ∧
      tail59
    let tail57 : Prop :=
      (MMLnonT.nPas = MMLnonT.nPcons ↔ False) ∧ (MMLnonT.nPapp = MMLnonT.nPcons ↔ False) ∧
      (MMLnonT.nPType = MMLnonT.nPcons ↔ False) ∧ (MMLnonT.nPTbase = MMLnonT.nPcons ↔ False) ∧
      (MMLnonT.nPEsfx = MMLnonT.nPcons ↔ False) ∧ (MMLnonT.nPEs = MMLnonT.nPcons ↔ False) ∧
      (MMLnonT.nPE = MMLnonT.nPcons ↔ False) ∧ (MMLnonT.nPConApp = MMLnonT.nPcons ↔ False) ∧
      (MMLnonT.nOptionalSignatureAscription = MMLnonT.nPcons ↔ False) ∧ (MMLnonT.nOptTypEqn = MMLnonT.nPcons ↔ False) ∧
      (MMLnonT.nOpID = MMLnonT.nPcons ↔ False) ∧ (MMLnonT.nNonETopLevelDecs = MMLnonT.nPcons ↔ False) ∧
      (MMLnonT.nMultOps = MMLnonT.nPcons ↔ False) ∧ (MMLnonT.nModPath = MMLnonT.nPcons ↔ False) ∧
      (MMLnonT.nListOps = MMLnonT.nPcons ↔ False) ∧ (MMLnonT.nLetDecs = MMLnonT.nPcons ↔ False) ∧
      (MMLnonT.nLetDec = MMLnonT.nPcons ↔ False) ∧ (MMLnonT.nFQV = MMLnonT.nPcons ↔ False) ∧
      (MMLnonT.nFDecl = MMLnonT.nPcons ↔ False) ∧ (MMLnonT.nEtyped = MMLnonT.nPcons ↔ False) ∧
      (MMLnonT.nEtuple = MMLnonT.nPcons ↔ False) ∧ (MMLnonT.nEseq = MMLnonT.nPcons ↔ False) ∧
      (MMLnonT.nErel = MMLnonT.nPcons ↔ False) ∧ (MMLnonT.nEmult = MMLnonT.nPcons ↔ False) ∧
      (MMLnonT.nElogicOR = MMLnonT.nPcons ↔ False) ∧ (MMLnonT.nElogicAND = MMLnonT.nPcons ↔ False) ∧
      (MMLnonT.nEliteral = MMLnonT.nPcons ↔ False) ∧ (MMLnonT.nElistop = MMLnonT.nPcons ↔ False) ∧
      (MMLnonT.nElist2 = MMLnonT.nPcons ↔ False) ∧ (MMLnonT.nElist1 = MMLnonT.nPcons ↔ False) ∧
      (MMLnonT.nEhandle = MMLnonT.nPcons ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nPcons ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nPcons ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nPcons ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nPcons ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nPcons ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nPcons ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nPcons ↔ False) ∧
      (MMLnonT.nDtypeDecl = MMLnonT.nPcons ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nPcons ↔ False) ∧
      (MMLnonT.nDecls = MMLnonT.nPcons ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nPcons ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nPcons ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nPcons ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nPcons ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nPcons ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nPcons ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nPcons ↔ False) ∧
      (MMLnonT.nPbaseList1 = MMLnonT.nPbase ↔ False) ∧ (MMLnonT.nPbaseList1 = MMLnonT.nPatternList ↔ False) ∧
      tail58
    let tail56 : Prop :=
      (MMLnonT.nPcons = MMLnonT.nPType ↔ False) ∧ (MMLnonT.nPcons = MMLnonT.nPTbase ↔ False) ∧
      (MMLnonT.nPcons = MMLnonT.nPEsfx ↔ False) ∧ (MMLnonT.nPcons = MMLnonT.nPEs ↔ False) ∧
      (MMLnonT.nPcons = MMLnonT.nPE ↔ False) ∧ (MMLnonT.nPcons = MMLnonT.nPConApp ↔ False) ∧
      (MMLnonT.nPcons = MMLnonT.nOptionalSignatureAscription ↔ False) ∧ (MMLnonT.nPcons = MMLnonT.nOptTypEqn ↔ False) ∧
      (MMLnonT.nPcons = MMLnonT.nOpID ↔ False) ∧ (MMLnonT.nPcons = MMLnonT.nNonETopLevelDecs ↔ False) ∧
      (MMLnonT.nPcons = MMLnonT.nMultOps ↔ False) ∧ (MMLnonT.nPcons = MMLnonT.nModPath ↔ False) ∧
      (MMLnonT.nPcons = MMLnonT.nListOps ↔ False) ∧ (MMLnonT.nPcons = MMLnonT.nLetDecs ↔ False) ∧
      (MMLnonT.nPcons = MMLnonT.nLetDec ↔ False) ∧ (MMLnonT.nPcons = MMLnonT.nFQV ↔ False) ∧
      (MMLnonT.nPcons = MMLnonT.nFDecl ↔ False) ∧ (MMLnonT.nPcons = MMLnonT.nEtyped ↔ False) ∧
      (MMLnonT.nPcons = MMLnonT.nEtuple ↔ False) ∧ (MMLnonT.nPcons = MMLnonT.nEseq ↔ False) ∧
      (MMLnonT.nPcons = MMLnonT.nErel ↔ False) ∧ (MMLnonT.nPcons = MMLnonT.nEmult ↔ False) ∧
      (MMLnonT.nPcons = MMLnonT.nElogicOR ↔ False) ∧ (MMLnonT.nPcons = MMLnonT.nElogicAND ↔ False) ∧
      (MMLnonT.nPcons = MMLnonT.nEliteral ↔ False) ∧ (MMLnonT.nPcons = MMLnonT.nElistop ↔ False) ∧
      (MMLnonT.nPcons = MMLnonT.nElist2 ↔ False) ∧ (MMLnonT.nPcons = MMLnonT.nElist1 ↔ False) ∧
      (MMLnonT.nPcons = MMLnonT.nEhandle ↔ False) ∧ (MMLnonT.nPcons = MMLnonT.nEcomp ↔ False) ∧
      (MMLnonT.nPcons = MMLnonT.nEbefore ↔ False) ∧ (MMLnonT.nPcons = MMLnonT.nEbase ↔ False) ∧
      (MMLnonT.nPcons = MMLnonT.nEapp ↔ False) ∧ (MMLnonT.nPcons = MMLnonT.nEadd ↔ False) ∧
      (MMLnonT.nPcons = MMLnonT.nE ↔ False) ∧ (MMLnonT.nPcons = MMLnonT.nDtypeDecls ↔ False) ∧
      (MMLnonT.nPcons = MMLnonT.nDtypeDecl ↔ False) ∧ (MMLnonT.nPcons = MMLnonT.nDtypeCons ↔ False) ∧
      (MMLnonT.nPcons = MMLnonT.nDecls ↔ False) ∧ (MMLnonT.nPcons = MMLnonT.nDecl ↔ False) ∧
      (MMLnonT.nPcons = MMLnonT.nDconstructor ↔ False) ∧ (MMLnonT.nPcons = MMLnonT.nDType ↔ False) ∧
      (MMLnonT.nPcons = MMLnonT.nConstructorName ↔ False) ∧ (MMLnonT.nPcons = MMLnonT.nCompOps ↔ False) ∧
      (MMLnonT.nPcons = MMLnonT.nAndFDecls ↔ False) ∧ (MMLnonT.nPcons = MMLnonT.nAddOps ↔ False) ∧
      (MMLnonT.nPbaseList1 = MMLnonT.nPcons ↔ False) ∧ (MMLnonT.nPbase = MMLnonT.nPcons ↔ False) ∧
      (MMLnonT.nPatternList = MMLnonT.nPcons ↔ False) ∧ (MMLnonT.nPattern = MMLnonT.nPcons ↔ False) ∧
      tail57
    let tail55 : Prop :=
      (MMLnonT.nPEsfx = MMLnonT.nPtuple ↔ False) ∧ (MMLnonT.nPEs = MMLnonT.nPtuple ↔ False) ∧
      (MMLnonT.nPE = MMLnonT.nPtuple ↔ False) ∧ (MMLnonT.nPConApp = MMLnonT.nPtuple ↔ False) ∧
      (MMLnonT.nOptionalSignatureAscription = MMLnonT.nPtuple ↔ False) ∧ (MMLnonT.nOptTypEqn = MMLnonT.nPtuple ↔ False) ∧
      (MMLnonT.nOpID = MMLnonT.nPtuple ↔ False) ∧ (MMLnonT.nNonETopLevelDecs = MMLnonT.nPtuple ↔ False) ∧
      (MMLnonT.nMultOps = MMLnonT.nPtuple ↔ False) ∧ (MMLnonT.nModPath = MMLnonT.nPtuple ↔ False) ∧
      (MMLnonT.nListOps = MMLnonT.nPtuple ↔ False) ∧ (MMLnonT.nLetDecs = MMLnonT.nPtuple ↔ False) ∧
      (MMLnonT.nLetDec = MMLnonT.nPtuple ↔ False) ∧ (MMLnonT.nFQV = MMLnonT.nPtuple ↔ False) ∧
      (MMLnonT.nFDecl = MMLnonT.nPtuple ↔ False) ∧ (MMLnonT.nEtyped = MMLnonT.nPtuple ↔ False) ∧
      (MMLnonT.nEtuple = MMLnonT.nPtuple ↔ False) ∧ (MMLnonT.nEseq = MMLnonT.nPtuple ↔ False) ∧
      (MMLnonT.nErel = MMLnonT.nPtuple ↔ False) ∧ (MMLnonT.nEmult = MMLnonT.nPtuple ↔ False) ∧
      (MMLnonT.nElogicOR = MMLnonT.nPtuple ↔ False) ∧ (MMLnonT.nElogicAND = MMLnonT.nPtuple ↔ False) ∧
      (MMLnonT.nEliteral = MMLnonT.nPtuple ↔ False) ∧ (MMLnonT.nElistop = MMLnonT.nPtuple ↔ False) ∧
      (MMLnonT.nElist2 = MMLnonT.nPtuple ↔ False) ∧ (MMLnonT.nElist1 = MMLnonT.nPtuple ↔ False) ∧
      (MMLnonT.nEhandle = MMLnonT.nPtuple ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nPtuple ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nPtuple ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nPtuple ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nPtuple ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nPtuple ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nPtuple ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nPtuple ↔ False) ∧
      (MMLnonT.nDtypeDecl = MMLnonT.nPtuple ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nPtuple ↔ False) ∧
      (MMLnonT.nDecls = MMLnonT.nPtuple ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nPtuple ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nPtuple ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nPtuple ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nPtuple ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nPtuple ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nPtuple ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nPtuple ↔ False) ∧
      (MMLnonT.nPcons = MMLnonT.nPbaseList1 ↔ False) ∧ (MMLnonT.nPcons = MMLnonT.nPbase ↔ False) ∧
      (MMLnonT.nPcons = MMLnonT.nPatternList ↔ False) ∧ (MMLnonT.nPcons = MMLnonT.nPattern ↔ False) ∧
      (MMLnonT.nPcons = MMLnonT.nPas ↔ False) ∧ (MMLnonT.nPcons = MMLnonT.nPapp ↔ False) ∧
      tail56
    let tail54 : Prop :=
      (MMLnonT.nPtuple = MMLnonT.nPConApp ↔ False) ∧ (MMLnonT.nPtuple = MMLnonT.nOptionalSignatureAscription ↔ False) ∧
      (MMLnonT.nPtuple = MMLnonT.nOptTypEqn ↔ False) ∧ (MMLnonT.nPtuple = MMLnonT.nOpID ↔ False) ∧
      (MMLnonT.nPtuple = MMLnonT.nNonETopLevelDecs ↔ False) ∧ (MMLnonT.nPtuple = MMLnonT.nMultOps ↔ False) ∧
      (MMLnonT.nPtuple = MMLnonT.nModPath ↔ False) ∧ (MMLnonT.nPtuple = MMLnonT.nListOps ↔ False) ∧
      (MMLnonT.nPtuple = MMLnonT.nLetDecs ↔ False) ∧ (MMLnonT.nPtuple = MMLnonT.nLetDec ↔ False) ∧
      (MMLnonT.nPtuple = MMLnonT.nFQV ↔ False) ∧ (MMLnonT.nPtuple = MMLnonT.nFDecl ↔ False) ∧
      (MMLnonT.nPtuple = MMLnonT.nEtyped ↔ False) ∧ (MMLnonT.nPtuple = MMLnonT.nEtuple ↔ False) ∧
      (MMLnonT.nPtuple = MMLnonT.nEseq ↔ False) ∧ (MMLnonT.nPtuple = MMLnonT.nErel ↔ False) ∧
      (MMLnonT.nPtuple = MMLnonT.nEmult ↔ False) ∧ (MMLnonT.nPtuple = MMLnonT.nElogicOR ↔ False) ∧
      (MMLnonT.nPtuple = MMLnonT.nElogicAND ↔ False) ∧ (MMLnonT.nPtuple = MMLnonT.nEliteral ↔ False) ∧
      (MMLnonT.nPtuple = MMLnonT.nElistop ↔ False) ∧ (MMLnonT.nPtuple = MMLnonT.nElist2 ↔ False) ∧
      (MMLnonT.nPtuple = MMLnonT.nElist1 ↔ False) ∧ (MMLnonT.nPtuple = MMLnonT.nEhandle ↔ False) ∧
      (MMLnonT.nPtuple = MMLnonT.nEcomp ↔ False) ∧ (MMLnonT.nPtuple = MMLnonT.nEbefore ↔ False) ∧
      (MMLnonT.nPtuple = MMLnonT.nEbase ↔ False) ∧ (MMLnonT.nPtuple = MMLnonT.nEapp ↔ False) ∧
      (MMLnonT.nPtuple = MMLnonT.nEadd ↔ False) ∧ (MMLnonT.nPtuple = MMLnonT.nE ↔ False) ∧
      (MMLnonT.nPtuple = MMLnonT.nDtypeDecls ↔ False) ∧ (MMLnonT.nPtuple = MMLnonT.nDtypeDecl ↔ False) ∧
      (MMLnonT.nPtuple = MMLnonT.nDtypeCons ↔ False) ∧ (MMLnonT.nPtuple = MMLnonT.nDecls ↔ False) ∧
      (MMLnonT.nPtuple = MMLnonT.nDecl ↔ False) ∧ (MMLnonT.nPtuple = MMLnonT.nDconstructor ↔ False) ∧
      (MMLnonT.nPtuple = MMLnonT.nDType ↔ False) ∧ (MMLnonT.nPtuple = MMLnonT.nConstructorName ↔ False) ∧
      (MMLnonT.nPtuple = MMLnonT.nCompOps ↔ False) ∧ (MMLnonT.nPtuple = MMLnonT.nAndFDecls ↔ False) ∧
      (MMLnonT.nPtuple = MMLnonT.nAddOps ↔ False) ∧ (MMLnonT.nPcons = MMLnonT.nPtuple ↔ False) ∧
      (MMLnonT.nPbaseList1 = MMLnonT.nPtuple ↔ False) ∧ (MMLnonT.nPbase = MMLnonT.nPtuple ↔ False) ∧
      (MMLnonT.nPatternList = MMLnonT.nPtuple ↔ False) ∧ (MMLnonT.nPattern = MMLnonT.nPtuple ↔ False) ∧
      (MMLnonT.nPas = MMLnonT.nPtuple ↔ False) ∧ (MMLnonT.nPapp = MMLnonT.nPtuple ↔ False) ∧
      (MMLnonT.nPType = MMLnonT.nPtuple ↔ False) ∧ (MMLnonT.nPTbase = MMLnonT.nPtuple ↔ False) ∧
      tail55
    let tail53 : Prop :=
      (MMLnonT.nOpID = MMLnonT.nRelOps ↔ False) ∧ (MMLnonT.nNonETopLevelDecs = MMLnonT.nRelOps ↔ False) ∧
      (MMLnonT.nMultOps = MMLnonT.nRelOps ↔ False) ∧ (MMLnonT.nModPath = MMLnonT.nRelOps ↔ False) ∧
      (MMLnonT.nListOps = MMLnonT.nRelOps ↔ False) ∧ (MMLnonT.nLetDecs = MMLnonT.nRelOps ↔ False) ∧
      (MMLnonT.nLetDec = MMLnonT.nRelOps ↔ False) ∧ (MMLnonT.nFQV = MMLnonT.nRelOps ↔ False) ∧
      (MMLnonT.nFDecl = MMLnonT.nRelOps ↔ False) ∧ (MMLnonT.nEtyped = MMLnonT.nRelOps ↔ False) ∧
      (MMLnonT.nEtuple = MMLnonT.nRelOps ↔ False) ∧ (MMLnonT.nEseq = MMLnonT.nRelOps ↔ False) ∧
      (MMLnonT.nErel = MMLnonT.nRelOps ↔ False) ∧ (MMLnonT.nEmult = MMLnonT.nRelOps ↔ False) ∧
      (MMLnonT.nElogicOR = MMLnonT.nRelOps ↔ False) ∧ (MMLnonT.nElogicAND = MMLnonT.nRelOps ↔ False) ∧
      (MMLnonT.nEliteral = MMLnonT.nRelOps ↔ False) ∧ (MMLnonT.nElistop = MMLnonT.nRelOps ↔ False) ∧
      (MMLnonT.nElist2 = MMLnonT.nRelOps ↔ False) ∧ (MMLnonT.nElist1 = MMLnonT.nRelOps ↔ False) ∧
      (MMLnonT.nEhandle = MMLnonT.nRelOps ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nRelOps ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nRelOps ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nRelOps ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nRelOps ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nRelOps ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nRelOps ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nRelOps ↔ False) ∧
      (MMLnonT.nDtypeDecl = MMLnonT.nRelOps ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nRelOps ↔ False) ∧
      (MMLnonT.nDecls = MMLnonT.nRelOps ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nRelOps ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nRelOps ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nRelOps ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nRelOps ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nRelOps ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nRelOps ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nRelOps ↔ False) ∧
      (MMLnonT.nPtuple = MMLnonT.nPcons ↔ False) ∧ (MMLnonT.nPtuple = MMLnonT.nPbaseList1 ↔ False) ∧
      (MMLnonT.nPtuple = MMLnonT.nPbase ↔ False) ∧ (MMLnonT.nPtuple = MMLnonT.nPatternList ↔ False) ∧
      (MMLnonT.nPtuple = MMLnonT.nPattern ↔ False) ∧ (MMLnonT.nPtuple = MMLnonT.nPas ↔ False) ∧
      (MMLnonT.nPtuple = MMLnonT.nPapp ↔ False) ∧ (MMLnonT.nPtuple = MMLnonT.nPType ↔ False) ∧
      (MMLnonT.nPtuple = MMLnonT.nPTbase ↔ False) ∧ (MMLnonT.nPtuple = MMLnonT.nPEsfx ↔ False) ∧
      (MMLnonT.nPtuple = MMLnonT.nPEs ↔ False) ∧ (MMLnonT.nPtuple = MMLnonT.nPE ↔ False) ∧
      tail54
    let tail52 : Prop :=
      (MMLnonT.nRelOps = MMLnonT.nListOps ↔ False) ∧ (MMLnonT.nRelOps = MMLnonT.nLetDecs ↔ False) ∧
      (MMLnonT.nRelOps = MMLnonT.nLetDec ↔ False) ∧ (MMLnonT.nRelOps = MMLnonT.nFQV ↔ False) ∧
      (MMLnonT.nRelOps = MMLnonT.nFDecl ↔ False) ∧ (MMLnonT.nRelOps = MMLnonT.nEtyped ↔ False) ∧
      (MMLnonT.nRelOps = MMLnonT.nEtuple ↔ False) ∧ (MMLnonT.nRelOps = MMLnonT.nEseq ↔ False) ∧
      (MMLnonT.nRelOps = MMLnonT.nErel ↔ False) ∧ (MMLnonT.nRelOps = MMLnonT.nEmult ↔ False) ∧
      (MMLnonT.nRelOps = MMLnonT.nElogicOR ↔ False) ∧ (MMLnonT.nRelOps = MMLnonT.nElogicAND ↔ False) ∧
      (MMLnonT.nRelOps = MMLnonT.nEliteral ↔ False) ∧ (MMLnonT.nRelOps = MMLnonT.nElistop ↔ False) ∧
      (MMLnonT.nRelOps = MMLnonT.nElist2 ↔ False) ∧ (MMLnonT.nRelOps = MMLnonT.nElist1 ↔ False) ∧
      (MMLnonT.nRelOps = MMLnonT.nEhandle ↔ False) ∧ (MMLnonT.nRelOps = MMLnonT.nEcomp ↔ False) ∧
      (MMLnonT.nRelOps = MMLnonT.nEbefore ↔ False) ∧ (MMLnonT.nRelOps = MMLnonT.nEbase ↔ False) ∧
      (MMLnonT.nRelOps = MMLnonT.nEapp ↔ False) ∧ (MMLnonT.nRelOps = MMLnonT.nEadd ↔ False) ∧
      (MMLnonT.nRelOps = MMLnonT.nE ↔ False) ∧ (MMLnonT.nRelOps = MMLnonT.nDtypeDecls ↔ False) ∧
      (MMLnonT.nRelOps = MMLnonT.nDtypeDecl ↔ False) ∧ (MMLnonT.nRelOps = MMLnonT.nDtypeCons ↔ False) ∧
      (MMLnonT.nRelOps = MMLnonT.nDecls ↔ False) ∧ (MMLnonT.nRelOps = MMLnonT.nDecl ↔ False) ∧
      (MMLnonT.nRelOps = MMLnonT.nDconstructor ↔ False) ∧ (MMLnonT.nRelOps = MMLnonT.nDType ↔ False) ∧
      (MMLnonT.nRelOps = MMLnonT.nConstructorName ↔ False) ∧ (MMLnonT.nRelOps = MMLnonT.nCompOps ↔ False) ∧
      (MMLnonT.nRelOps = MMLnonT.nAndFDecls ↔ False) ∧ (MMLnonT.nRelOps = MMLnonT.nAddOps ↔ False) ∧
      (MMLnonT.nPtuple = MMLnonT.nRelOps ↔ False) ∧ (MMLnonT.nPcons = MMLnonT.nRelOps ↔ False) ∧
      (MMLnonT.nPbaseList1 = MMLnonT.nRelOps ↔ False) ∧ (MMLnonT.nPbase = MMLnonT.nRelOps ↔ False) ∧
      (MMLnonT.nPatternList = MMLnonT.nRelOps ↔ False) ∧ (MMLnonT.nPattern = MMLnonT.nRelOps ↔ False) ∧
      (MMLnonT.nPas = MMLnonT.nRelOps ↔ False) ∧ (MMLnonT.nPapp = MMLnonT.nRelOps ↔ False) ∧
      (MMLnonT.nPType = MMLnonT.nRelOps ↔ False) ∧ (MMLnonT.nPTbase = MMLnonT.nRelOps ↔ False) ∧
      (MMLnonT.nPEsfx = MMLnonT.nRelOps ↔ False) ∧ (MMLnonT.nPEs = MMLnonT.nRelOps ↔ False) ∧
      (MMLnonT.nPE = MMLnonT.nRelOps ↔ False) ∧ (MMLnonT.nPConApp = MMLnonT.nRelOps ↔ False) ∧
      (MMLnonT.nOptionalSignatureAscription = MMLnonT.nRelOps ↔ False) ∧ (MMLnonT.nOptTypEqn = MMLnonT.nRelOps ↔ False) ∧
      tail53
    let tail51 : Prop :=
      (MMLnonT.nFDecl = MMLnonT.nSignatureValue ↔ False) ∧ (MMLnonT.nEtyped = MMLnonT.nSignatureValue ↔ False) ∧
      (MMLnonT.nEtuple = MMLnonT.nSignatureValue ↔ False) ∧ (MMLnonT.nEseq = MMLnonT.nSignatureValue ↔ False) ∧
      (MMLnonT.nErel = MMLnonT.nSignatureValue ↔ False) ∧ (MMLnonT.nEmult = MMLnonT.nSignatureValue ↔ False) ∧
      (MMLnonT.nElogicOR = MMLnonT.nSignatureValue ↔ False) ∧ (MMLnonT.nElogicAND = MMLnonT.nSignatureValue ↔ False) ∧
      (MMLnonT.nEliteral = MMLnonT.nSignatureValue ↔ False) ∧ (MMLnonT.nElistop = MMLnonT.nSignatureValue ↔ False) ∧
      (MMLnonT.nElist2 = MMLnonT.nSignatureValue ↔ False) ∧ (MMLnonT.nElist1 = MMLnonT.nSignatureValue ↔ False) ∧
      (MMLnonT.nEhandle = MMLnonT.nSignatureValue ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nSignatureValue ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nSignatureValue ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nSignatureValue ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nSignatureValue ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nSignatureValue ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nSignatureValue ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nSignatureValue ↔ False) ∧
      (MMLnonT.nDtypeDecl = MMLnonT.nSignatureValue ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nSignatureValue ↔ False) ∧
      (MMLnonT.nDecls = MMLnonT.nSignatureValue ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nSignatureValue ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nSignatureValue ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nSignatureValue ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nSignatureValue ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nSignatureValue ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nSignatureValue ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nSignatureValue ↔ False) ∧
      (MMLnonT.nRelOps = MMLnonT.nPtuple ↔ False) ∧ (MMLnonT.nRelOps = MMLnonT.nPcons ↔ False) ∧
      (MMLnonT.nRelOps = MMLnonT.nPbaseList1 ↔ False) ∧ (MMLnonT.nRelOps = MMLnonT.nPbase ↔ False) ∧
      (MMLnonT.nRelOps = MMLnonT.nPatternList ↔ False) ∧ (MMLnonT.nRelOps = MMLnonT.nPattern ↔ False) ∧
      (MMLnonT.nRelOps = MMLnonT.nPas ↔ False) ∧ (MMLnonT.nRelOps = MMLnonT.nPapp ↔ False) ∧
      (MMLnonT.nRelOps = MMLnonT.nPType ↔ False) ∧ (MMLnonT.nRelOps = MMLnonT.nPTbase ↔ False) ∧
      (MMLnonT.nRelOps = MMLnonT.nPEsfx ↔ False) ∧ (MMLnonT.nRelOps = MMLnonT.nPEs ↔ False) ∧
      (MMLnonT.nRelOps = MMLnonT.nPE ↔ False) ∧ (MMLnonT.nRelOps = MMLnonT.nPConApp ↔ False) ∧
      (MMLnonT.nRelOps = MMLnonT.nOptionalSignatureAscription ↔ False) ∧ (MMLnonT.nRelOps = MMLnonT.nOptTypEqn ↔ False) ∧
      (MMLnonT.nRelOps = MMLnonT.nOpID ↔ False) ∧ (MMLnonT.nRelOps = MMLnonT.nNonETopLevelDecs ↔ False) ∧
      (MMLnonT.nRelOps = MMLnonT.nMultOps ↔ False) ∧ (MMLnonT.nRelOps = MMLnonT.nModPath ↔ False) ∧
      tail52
    let tail50 : Prop :=
      (MMLnonT.nSignatureValue = MMLnonT.nEmult ↔ False) ∧ (MMLnonT.nSignatureValue = MMLnonT.nElogicOR ↔ False) ∧
      (MMLnonT.nSignatureValue = MMLnonT.nElogicAND ↔ False) ∧ (MMLnonT.nSignatureValue = MMLnonT.nEliteral ↔ False) ∧
      (MMLnonT.nSignatureValue = MMLnonT.nElistop ↔ False) ∧ (MMLnonT.nSignatureValue = MMLnonT.nElist2 ↔ False) ∧
      (MMLnonT.nSignatureValue = MMLnonT.nElist1 ↔ False) ∧ (MMLnonT.nSignatureValue = MMLnonT.nEhandle ↔ False) ∧
      (MMLnonT.nSignatureValue = MMLnonT.nEcomp ↔ False) ∧ (MMLnonT.nSignatureValue = MMLnonT.nEbefore ↔ False) ∧
      (MMLnonT.nSignatureValue = MMLnonT.nEbase ↔ False) ∧ (MMLnonT.nSignatureValue = MMLnonT.nEapp ↔ False) ∧
      (MMLnonT.nSignatureValue = MMLnonT.nEadd ↔ False) ∧ (MMLnonT.nSignatureValue = MMLnonT.nE ↔ False) ∧
      (MMLnonT.nSignatureValue = MMLnonT.nDtypeDecls ↔ False) ∧ (MMLnonT.nSignatureValue = MMLnonT.nDtypeDecl ↔ False) ∧
      (MMLnonT.nSignatureValue = MMLnonT.nDtypeCons ↔ False) ∧ (MMLnonT.nSignatureValue = MMLnonT.nDecls ↔ False) ∧
      (MMLnonT.nSignatureValue = MMLnonT.nDecl ↔ False) ∧ (MMLnonT.nSignatureValue = MMLnonT.nDconstructor ↔ False) ∧
      (MMLnonT.nSignatureValue = MMLnonT.nDType ↔ False) ∧ (MMLnonT.nSignatureValue = MMLnonT.nConstructorName ↔ False) ∧
      (MMLnonT.nSignatureValue = MMLnonT.nCompOps ↔ False) ∧ (MMLnonT.nSignatureValue = MMLnonT.nAndFDecls ↔ False) ∧
      (MMLnonT.nSignatureValue = MMLnonT.nAddOps ↔ False) ∧ (MMLnonT.nRelOps = MMLnonT.nSignatureValue ↔ False) ∧
      (MMLnonT.nPtuple = MMLnonT.nSignatureValue ↔ False) ∧ (MMLnonT.nPcons = MMLnonT.nSignatureValue ↔ False) ∧
      (MMLnonT.nPbaseList1 = MMLnonT.nSignatureValue ↔ False) ∧ (MMLnonT.nPbase = MMLnonT.nSignatureValue ↔ False) ∧
      (MMLnonT.nPatternList = MMLnonT.nSignatureValue ↔ False) ∧ (MMLnonT.nPattern = MMLnonT.nSignatureValue ↔ False) ∧
      (MMLnonT.nPas = MMLnonT.nSignatureValue ↔ False) ∧ (MMLnonT.nPapp = MMLnonT.nSignatureValue ↔ False) ∧
      (MMLnonT.nPType = MMLnonT.nSignatureValue ↔ False) ∧ (MMLnonT.nPTbase = MMLnonT.nSignatureValue ↔ False) ∧
      (MMLnonT.nPEsfx = MMLnonT.nSignatureValue ↔ False) ∧ (MMLnonT.nPEs = MMLnonT.nSignatureValue ↔ False) ∧
      (MMLnonT.nPE = MMLnonT.nSignatureValue ↔ False) ∧ (MMLnonT.nPConApp = MMLnonT.nSignatureValue ↔ False) ∧
      (MMLnonT.nOptionalSignatureAscription = MMLnonT.nSignatureValue ↔ False) ∧ (MMLnonT.nOptTypEqn = MMLnonT.nSignatureValue ↔ False) ∧
      (MMLnonT.nOpID = MMLnonT.nSignatureValue ↔ False) ∧ (MMLnonT.nNonETopLevelDecs = MMLnonT.nSignatureValue ↔ False) ∧
      (MMLnonT.nMultOps = MMLnonT.nSignatureValue ↔ False) ∧ (MMLnonT.nModPath = MMLnonT.nSignatureValue ↔ False) ∧
      (MMLnonT.nListOps = MMLnonT.nSignatureValue ↔ False) ∧ (MMLnonT.nLetDecs = MMLnonT.nSignatureValue ↔ False) ∧
      (MMLnonT.nLetDec = MMLnonT.nSignatureValue ↔ False) ∧ (MMLnonT.nFQV = MMLnonT.nSignatureValue ↔ False) ∧
      tail51
    let tail49 : Prop :=
      (MMLnonT.nElist2 = MMLnonT.nSpecLine ↔ False) ∧ (MMLnonT.nElist1 = MMLnonT.nSpecLine ↔ False) ∧
      (MMLnonT.nEhandle = MMLnonT.nSpecLine ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nSpecLine ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nSpecLine ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nSpecLine ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nSpecLine ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nSpecLine ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nSpecLine ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nSpecLine ↔ False) ∧
      (MMLnonT.nDtypeDecl = MMLnonT.nSpecLine ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nSpecLine ↔ False) ∧
      (MMLnonT.nDecls = MMLnonT.nSpecLine ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nSpecLine ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nSpecLine ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nSpecLine ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nSpecLine ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nSpecLine ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nSpecLine ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nSpecLine ↔ False) ∧
      (MMLnonT.nSignatureValue = MMLnonT.nRelOps ↔ False) ∧ (MMLnonT.nSignatureValue = MMLnonT.nPtuple ↔ False) ∧
      (MMLnonT.nSignatureValue = MMLnonT.nPcons ↔ False) ∧ (MMLnonT.nSignatureValue = MMLnonT.nPbaseList1 ↔ False) ∧
      (MMLnonT.nSignatureValue = MMLnonT.nPbase ↔ False) ∧ (MMLnonT.nSignatureValue = MMLnonT.nPatternList ↔ False) ∧
      (MMLnonT.nSignatureValue = MMLnonT.nPattern ↔ False) ∧ (MMLnonT.nSignatureValue = MMLnonT.nPas ↔ False) ∧
      (MMLnonT.nSignatureValue = MMLnonT.nPapp ↔ False) ∧ (MMLnonT.nSignatureValue = MMLnonT.nPType ↔ False) ∧
      (MMLnonT.nSignatureValue = MMLnonT.nPTbase ↔ False) ∧ (MMLnonT.nSignatureValue = MMLnonT.nPEsfx ↔ False) ∧
      (MMLnonT.nSignatureValue = MMLnonT.nPEs ↔ False) ∧ (MMLnonT.nSignatureValue = MMLnonT.nPE ↔ False) ∧
      (MMLnonT.nSignatureValue = MMLnonT.nPConApp ↔ False) ∧ (MMLnonT.nSignatureValue = MMLnonT.nOptionalSignatureAscription ↔ False) ∧
      (MMLnonT.nSignatureValue = MMLnonT.nOptTypEqn ↔ False) ∧ (MMLnonT.nSignatureValue = MMLnonT.nOpID ↔ False) ∧
      (MMLnonT.nSignatureValue = MMLnonT.nNonETopLevelDecs ↔ False) ∧ (MMLnonT.nSignatureValue = MMLnonT.nMultOps ↔ False) ∧
      (MMLnonT.nSignatureValue = MMLnonT.nModPath ↔ False) ∧ (MMLnonT.nSignatureValue = MMLnonT.nListOps ↔ False) ∧
      (MMLnonT.nSignatureValue = MMLnonT.nLetDecs ↔ False) ∧ (MMLnonT.nSignatureValue = MMLnonT.nLetDec ↔ False) ∧
      (MMLnonT.nSignatureValue = MMLnonT.nFQV ↔ False) ∧ (MMLnonT.nSignatureValue = MMLnonT.nFDecl ↔ False) ∧
      (MMLnonT.nSignatureValue = MMLnonT.nEtyped ↔ False) ∧ (MMLnonT.nSignatureValue = MMLnonT.nEtuple ↔ False) ∧
      (MMLnonT.nSignatureValue = MMLnonT.nEseq ↔ False) ∧ (MMLnonT.nSignatureValue = MMLnonT.nErel ↔ False) ∧
      tail50
    let tail48 : Prop :=
      (MMLnonT.nSpecLine = MMLnonT.nEapp ↔ False) ∧ (MMLnonT.nSpecLine = MMLnonT.nEadd ↔ False) ∧
      (MMLnonT.nSpecLine = MMLnonT.nE ↔ False) ∧ (MMLnonT.nSpecLine = MMLnonT.nDtypeDecls ↔ False) ∧
      (MMLnonT.nSpecLine = MMLnonT.nDtypeDecl ↔ False) ∧ (MMLnonT.nSpecLine = MMLnonT.nDtypeCons ↔ False) ∧
      (MMLnonT.nSpecLine = MMLnonT.nDecls ↔ False) ∧ (MMLnonT.nSpecLine = MMLnonT.nDecl ↔ False) ∧
      (MMLnonT.nSpecLine = MMLnonT.nDconstructor ↔ False) ∧ (MMLnonT.nSpecLine = MMLnonT.nDType ↔ False) ∧
      (MMLnonT.nSpecLine = MMLnonT.nConstructorName ↔ False) ∧ (MMLnonT.nSpecLine = MMLnonT.nCompOps ↔ False) ∧
      (MMLnonT.nSpecLine = MMLnonT.nAndFDecls ↔ False) ∧ (MMLnonT.nSpecLine = MMLnonT.nAddOps ↔ False) ∧
      (MMLnonT.nSignatureValue = MMLnonT.nSpecLine ↔ False) ∧ (MMLnonT.nRelOps = MMLnonT.nSpecLine ↔ False) ∧
      (MMLnonT.nPtuple = MMLnonT.nSpecLine ↔ False) ∧ (MMLnonT.nPcons = MMLnonT.nSpecLine ↔ False) ∧
      (MMLnonT.nPbaseList1 = MMLnonT.nSpecLine ↔ False) ∧ (MMLnonT.nPbase = MMLnonT.nSpecLine ↔ False) ∧
      (MMLnonT.nPatternList = MMLnonT.nSpecLine ↔ False) ∧ (MMLnonT.nPattern = MMLnonT.nSpecLine ↔ False) ∧
      (MMLnonT.nPas = MMLnonT.nSpecLine ↔ False) ∧ (MMLnonT.nPapp = MMLnonT.nSpecLine ↔ False) ∧
      (MMLnonT.nPType = MMLnonT.nSpecLine ↔ False) ∧ (MMLnonT.nPTbase = MMLnonT.nSpecLine ↔ False) ∧
      (MMLnonT.nPEsfx = MMLnonT.nSpecLine ↔ False) ∧ (MMLnonT.nPEs = MMLnonT.nSpecLine ↔ False) ∧
      (MMLnonT.nPE = MMLnonT.nSpecLine ↔ False) ∧ (MMLnonT.nPConApp = MMLnonT.nSpecLine ↔ False) ∧
      (MMLnonT.nOptionalSignatureAscription = MMLnonT.nSpecLine ↔ False) ∧ (MMLnonT.nOptTypEqn = MMLnonT.nSpecLine ↔ False) ∧
      (MMLnonT.nOpID = MMLnonT.nSpecLine ↔ False) ∧ (MMLnonT.nNonETopLevelDecs = MMLnonT.nSpecLine ↔ False) ∧
      (MMLnonT.nMultOps = MMLnonT.nSpecLine ↔ False) ∧ (MMLnonT.nModPath = MMLnonT.nSpecLine ↔ False) ∧
      (MMLnonT.nListOps = MMLnonT.nSpecLine ↔ False) ∧ (MMLnonT.nLetDecs = MMLnonT.nSpecLine ↔ False) ∧
      (MMLnonT.nLetDec = MMLnonT.nSpecLine ↔ False) ∧ (MMLnonT.nFQV = MMLnonT.nSpecLine ↔ False) ∧
      (MMLnonT.nFDecl = MMLnonT.nSpecLine ↔ False) ∧ (MMLnonT.nEtyped = MMLnonT.nSpecLine ↔ False) ∧
      (MMLnonT.nEtuple = MMLnonT.nSpecLine ↔ False) ∧ (MMLnonT.nEseq = MMLnonT.nSpecLine ↔ False) ∧
      (MMLnonT.nErel = MMLnonT.nSpecLine ↔ False) ∧ (MMLnonT.nEmult = MMLnonT.nSpecLine ↔ False) ∧
      (MMLnonT.nElogicOR = MMLnonT.nSpecLine ↔ False) ∧ (MMLnonT.nElogicAND = MMLnonT.nSpecLine ↔ False) ∧
      (MMLnonT.nEliteral = MMLnonT.nSpecLine ↔ False) ∧ (MMLnonT.nElistop = MMLnonT.nSpecLine ↔ False) ∧
      tail49
    let tail47 : Prop :=
      (MMLnonT.nDecls = MMLnonT.nSpecLineList ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nSpecLineList ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nSpecLineList ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nSpecLineList ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nSpecLineList ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nSpecLineList ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nSpecLineList ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nSpecLineList ↔ False) ∧
      (MMLnonT.nSpecLine = MMLnonT.nSignatureValue ↔ False) ∧ (MMLnonT.nSpecLine = MMLnonT.nRelOps ↔ False) ∧
      (MMLnonT.nSpecLine = MMLnonT.nPtuple ↔ False) ∧ (MMLnonT.nSpecLine = MMLnonT.nPcons ↔ False) ∧
      (MMLnonT.nSpecLine = MMLnonT.nPbaseList1 ↔ False) ∧ (MMLnonT.nSpecLine = MMLnonT.nPbase ↔ False) ∧
      (MMLnonT.nSpecLine = MMLnonT.nPatternList ↔ False) ∧ (MMLnonT.nSpecLine = MMLnonT.nPattern ↔ False) ∧
      (MMLnonT.nSpecLine = MMLnonT.nPas ↔ False) ∧ (MMLnonT.nSpecLine = MMLnonT.nPapp ↔ False) ∧
      (MMLnonT.nSpecLine = MMLnonT.nPType ↔ False) ∧ (MMLnonT.nSpecLine = MMLnonT.nPTbase ↔ False) ∧
      (MMLnonT.nSpecLine = MMLnonT.nPEsfx ↔ False) ∧ (MMLnonT.nSpecLine = MMLnonT.nPEs ↔ False) ∧
      (MMLnonT.nSpecLine = MMLnonT.nPE ↔ False) ∧ (MMLnonT.nSpecLine = MMLnonT.nPConApp ↔ False) ∧
      (MMLnonT.nSpecLine = MMLnonT.nOptionalSignatureAscription ↔ False) ∧ (MMLnonT.nSpecLine = MMLnonT.nOptTypEqn ↔ False) ∧
      (MMLnonT.nSpecLine = MMLnonT.nOpID ↔ False) ∧ (MMLnonT.nSpecLine = MMLnonT.nNonETopLevelDecs ↔ False) ∧
      (MMLnonT.nSpecLine = MMLnonT.nMultOps ↔ False) ∧ (MMLnonT.nSpecLine = MMLnonT.nModPath ↔ False) ∧
      (MMLnonT.nSpecLine = MMLnonT.nListOps ↔ False) ∧ (MMLnonT.nSpecLine = MMLnonT.nLetDecs ↔ False) ∧
      (MMLnonT.nSpecLine = MMLnonT.nLetDec ↔ False) ∧ (MMLnonT.nSpecLine = MMLnonT.nFQV ↔ False) ∧
      (MMLnonT.nSpecLine = MMLnonT.nFDecl ↔ False) ∧ (MMLnonT.nSpecLine = MMLnonT.nEtyped ↔ False) ∧
      (MMLnonT.nSpecLine = MMLnonT.nEtuple ↔ False) ∧ (MMLnonT.nSpecLine = MMLnonT.nEseq ↔ False) ∧
      (MMLnonT.nSpecLine = MMLnonT.nErel ↔ False) ∧ (MMLnonT.nSpecLine = MMLnonT.nEmult ↔ False) ∧
      (MMLnonT.nSpecLine = MMLnonT.nElogicOR ↔ False) ∧ (MMLnonT.nSpecLine = MMLnonT.nElogicAND ↔ False) ∧
      (MMLnonT.nSpecLine = MMLnonT.nEliteral ↔ False) ∧ (MMLnonT.nSpecLine = MMLnonT.nElistop ↔ False) ∧
      (MMLnonT.nSpecLine = MMLnonT.nElist2 ↔ False) ∧ (MMLnonT.nSpecLine = MMLnonT.nElist1 ↔ False) ∧
      (MMLnonT.nSpecLine = MMLnonT.nEhandle ↔ False) ∧ (MMLnonT.nSpecLine = MMLnonT.nEcomp ↔ False) ∧
      (MMLnonT.nSpecLine = MMLnonT.nEbefore ↔ False) ∧ (MMLnonT.nSpecLine = MMLnonT.nEbase ↔ False) ∧
      tail48
    let tail46 : Prop :=
      (MMLnonT.nSpecLineList = MMLnonT.nAddOps ↔ False) ∧ (MMLnonT.nSpecLine = MMLnonT.nSpecLineList ↔ False) ∧
      (MMLnonT.nSignatureValue = MMLnonT.nSpecLineList ↔ False) ∧ (MMLnonT.nRelOps = MMLnonT.nSpecLineList ↔ False) ∧
      (MMLnonT.nPtuple = MMLnonT.nSpecLineList ↔ False) ∧ (MMLnonT.nPcons = MMLnonT.nSpecLineList ↔ False) ∧
      (MMLnonT.nPbaseList1 = MMLnonT.nSpecLineList ↔ False) ∧ (MMLnonT.nPbase = MMLnonT.nSpecLineList ↔ False) ∧
      (MMLnonT.nPatternList = MMLnonT.nSpecLineList ↔ False) ∧ (MMLnonT.nPattern = MMLnonT.nSpecLineList ↔ False) ∧
      (MMLnonT.nPas = MMLnonT.nSpecLineList ↔ False) ∧ (MMLnonT.nPapp = MMLnonT.nSpecLineList ↔ False) ∧
      (MMLnonT.nPType = MMLnonT.nSpecLineList ↔ False) ∧ (MMLnonT.nPTbase = MMLnonT.nSpecLineList ↔ False) ∧
      (MMLnonT.nPEsfx = MMLnonT.nSpecLineList ↔ False) ∧ (MMLnonT.nPEs = MMLnonT.nSpecLineList ↔ False) ∧
      (MMLnonT.nPE = MMLnonT.nSpecLineList ↔ False) ∧ (MMLnonT.nPConApp = MMLnonT.nSpecLineList ↔ False) ∧
      (MMLnonT.nOptionalSignatureAscription = MMLnonT.nSpecLineList ↔ False) ∧ (MMLnonT.nOptTypEqn = MMLnonT.nSpecLineList ↔ False) ∧
      (MMLnonT.nOpID = MMLnonT.nSpecLineList ↔ False) ∧ (MMLnonT.nNonETopLevelDecs = MMLnonT.nSpecLineList ↔ False) ∧
      (MMLnonT.nMultOps = MMLnonT.nSpecLineList ↔ False) ∧ (MMLnonT.nModPath = MMLnonT.nSpecLineList ↔ False) ∧
      (MMLnonT.nListOps = MMLnonT.nSpecLineList ↔ False) ∧ (MMLnonT.nLetDecs = MMLnonT.nSpecLineList ↔ False) ∧
      (MMLnonT.nLetDec = MMLnonT.nSpecLineList ↔ False) ∧ (MMLnonT.nFQV = MMLnonT.nSpecLineList ↔ False) ∧
      (MMLnonT.nFDecl = MMLnonT.nSpecLineList ↔ False) ∧ (MMLnonT.nEtyped = MMLnonT.nSpecLineList ↔ False) ∧
      (MMLnonT.nEtuple = MMLnonT.nSpecLineList ↔ False) ∧ (MMLnonT.nEseq = MMLnonT.nSpecLineList ↔ False) ∧
      (MMLnonT.nErel = MMLnonT.nSpecLineList ↔ False) ∧ (MMLnonT.nEmult = MMLnonT.nSpecLineList ↔ False) ∧
      (MMLnonT.nElogicOR = MMLnonT.nSpecLineList ↔ False) ∧ (MMLnonT.nElogicAND = MMLnonT.nSpecLineList ↔ False) ∧
      (MMLnonT.nEliteral = MMLnonT.nSpecLineList ↔ False) ∧ (MMLnonT.nElistop = MMLnonT.nSpecLineList ↔ False) ∧
      (MMLnonT.nElist2 = MMLnonT.nSpecLineList ↔ False) ∧ (MMLnonT.nElist1 = MMLnonT.nSpecLineList ↔ False) ∧
      (MMLnonT.nEhandle = MMLnonT.nSpecLineList ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nSpecLineList ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nSpecLineList ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nSpecLineList ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nSpecLineList ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nSpecLineList ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nSpecLineList ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nSpecLineList ↔ False) ∧
      (MMLnonT.nDtypeDecl = MMLnonT.nSpecLineList ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nSpecLineList ↔ False) ∧
      tail47
    let tail45 : Prop :=
      (MMLnonT.nSpecLineList = MMLnonT.nPbase ↔ False) ∧ (MMLnonT.nSpecLineList = MMLnonT.nPatternList ↔ False) ∧
      (MMLnonT.nSpecLineList = MMLnonT.nPattern ↔ False) ∧ (MMLnonT.nSpecLineList = MMLnonT.nPas ↔ False) ∧
      (MMLnonT.nSpecLineList = MMLnonT.nPapp ↔ False) ∧ (MMLnonT.nSpecLineList = MMLnonT.nPType ↔ False) ∧
      (MMLnonT.nSpecLineList = MMLnonT.nPTbase ↔ False) ∧ (MMLnonT.nSpecLineList = MMLnonT.nPEsfx ↔ False) ∧
      (MMLnonT.nSpecLineList = MMLnonT.nPEs ↔ False) ∧ (MMLnonT.nSpecLineList = MMLnonT.nPE ↔ False) ∧
      (MMLnonT.nSpecLineList = MMLnonT.nPConApp ↔ False) ∧ (MMLnonT.nSpecLineList = MMLnonT.nOptionalSignatureAscription ↔ False) ∧
      (MMLnonT.nSpecLineList = MMLnonT.nOptTypEqn ↔ False) ∧ (MMLnonT.nSpecLineList = MMLnonT.nOpID ↔ False) ∧
      (MMLnonT.nSpecLineList = MMLnonT.nNonETopLevelDecs ↔ False) ∧ (MMLnonT.nSpecLineList = MMLnonT.nMultOps ↔ False) ∧
      (MMLnonT.nSpecLineList = MMLnonT.nModPath ↔ False) ∧ (MMLnonT.nSpecLineList = MMLnonT.nListOps ↔ False) ∧
      (MMLnonT.nSpecLineList = MMLnonT.nLetDecs ↔ False) ∧ (MMLnonT.nSpecLineList = MMLnonT.nLetDec ↔ False) ∧
      (MMLnonT.nSpecLineList = MMLnonT.nFQV ↔ False) ∧ (MMLnonT.nSpecLineList = MMLnonT.nFDecl ↔ False) ∧
      (MMLnonT.nSpecLineList = MMLnonT.nEtyped ↔ False) ∧ (MMLnonT.nSpecLineList = MMLnonT.nEtuple ↔ False) ∧
      (MMLnonT.nSpecLineList = MMLnonT.nEseq ↔ False) ∧ (MMLnonT.nSpecLineList = MMLnonT.nErel ↔ False) ∧
      (MMLnonT.nSpecLineList = MMLnonT.nEmult ↔ False) ∧ (MMLnonT.nSpecLineList = MMLnonT.nElogicOR ↔ False) ∧
      (MMLnonT.nSpecLineList = MMLnonT.nElogicAND ↔ False) ∧ (MMLnonT.nSpecLineList = MMLnonT.nEliteral ↔ False) ∧
      (MMLnonT.nSpecLineList = MMLnonT.nElistop ↔ False) ∧ (MMLnonT.nSpecLineList = MMLnonT.nElist2 ↔ False) ∧
      (MMLnonT.nSpecLineList = MMLnonT.nElist1 ↔ False) ∧ (MMLnonT.nSpecLineList = MMLnonT.nEhandle ↔ False) ∧
      (MMLnonT.nSpecLineList = MMLnonT.nEcomp ↔ False) ∧ (MMLnonT.nSpecLineList = MMLnonT.nEbefore ↔ False) ∧
      (MMLnonT.nSpecLineList = MMLnonT.nEbase ↔ False) ∧ (MMLnonT.nSpecLineList = MMLnonT.nEapp ↔ False) ∧
      (MMLnonT.nSpecLineList = MMLnonT.nEadd ↔ False) ∧ (MMLnonT.nSpecLineList = MMLnonT.nE ↔ False) ∧
      (MMLnonT.nSpecLineList = MMLnonT.nDtypeDecls ↔ False) ∧ (MMLnonT.nSpecLineList = MMLnonT.nDtypeDecl ↔ False) ∧
      (MMLnonT.nSpecLineList = MMLnonT.nDtypeCons ↔ False) ∧ (MMLnonT.nSpecLineList = MMLnonT.nDecls ↔ False) ∧
      (MMLnonT.nSpecLineList = MMLnonT.nDecl ↔ False) ∧ (MMLnonT.nSpecLineList = MMLnonT.nDconstructor ↔ False) ∧
      (MMLnonT.nSpecLineList = MMLnonT.nDType ↔ False) ∧ (MMLnonT.nSpecLineList = MMLnonT.nConstructorName ↔ False) ∧
      (MMLnonT.nSpecLineList = MMLnonT.nCompOps ↔ False) ∧ (MMLnonT.nSpecLineList = MMLnonT.nAndFDecls ↔ False) ∧
      tail46
    let tail44 : Prop :=
      (MMLnonT.nPEsfx = MMLnonT.nStructName ↔ False) ∧ (MMLnonT.nPEs = MMLnonT.nStructName ↔ False) ∧
      (MMLnonT.nPE = MMLnonT.nStructName ↔ False) ∧ (MMLnonT.nPConApp = MMLnonT.nStructName ↔ False) ∧
      (MMLnonT.nOptionalSignatureAscription = MMLnonT.nStructName ↔ False) ∧ (MMLnonT.nOptTypEqn = MMLnonT.nStructName ↔ False) ∧
      (MMLnonT.nOpID = MMLnonT.nStructName ↔ False) ∧ (MMLnonT.nNonETopLevelDecs = MMLnonT.nStructName ↔ False) ∧
      (MMLnonT.nMultOps = MMLnonT.nStructName ↔ False) ∧ (MMLnonT.nModPath = MMLnonT.nStructName ↔ False) ∧
      (MMLnonT.nListOps = MMLnonT.nStructName ↔ False) ∧ (MMLnonT.nLetDecs = MMLnonT.nStructName ↔ False) ∧
      (MMLnonT.nLetDec = MMLnonT.nStructName ↔ False) ∧ (MMLnonT.nFQV = MMLnonT.nStructName ↔ False) ∧
      (MMLnonT.nFDecl = MMLnonT.nStructName ↔ False) ∧ (MMLnonT.nEtyped = MMLnonT.nStructName ↔ False) ∧
      (MMLnonT.nEtuple = MMLnonT.nStructName ↔ False) ∧ (MMLnonT.nEseq = MMLnonT.nStructName ↔ False) ∧
      (MMLnonT.nErel = MMLnonT.nStructName ↔ False) ∧ (MMLnonT.nEmult = MMLnonT.nStructName ↔ False) ∧
      (MMLnonT.nElogicOR = MMLnonT.nStructName ↔ False) ∧ (MMLnonT.nElogicAND = MMLnonT.nStructName ↔ False) ∧
      (MMLnonT.nEliteral = MMLnonT.nStructName ↔ False) ∧ (MMLnonT.nElistop = MMLnonT.nStructName ↔ False) ∧
      (MMLnonT.nElist2 = MMLnonT.nStructName ↔ False) ∧ (MMLnonT.nElist1 = MMLnonT.nStructName ↔ False) ∧
      (MMLnonT.nEhandle = MMLnonT.nStructName ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nStructName ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nStructName ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nStructName ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nStructName ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nStructName ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nStructName ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nStructName ↔ False) ∧
      (MMLnonT.nDtypeDecl = MMLnonT.nStructName ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nStructName ↔ False) ∧
      (MMLnonT.nDecls = MMLnonT.nStructName ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nStructName ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nStructName ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nStructName ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nStructName ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nStructName ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nStructName ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nStructName ↔ False) ∧
      (MMLnonT.nSpecLineList = MMLnonT.nSpecLine ↔ False) ∧ (MMLnonT.nSpecLineList = MMLnonT.nSignatureValue ↔ False) ∧
      (MMLnonT.nSpecLineList = MMLnonT.nRelOps ↔ False) ∧ (MMLnonT.nSpecLineList = MMLnonT.nPtuple ↔ False) ∧
      (MMLnonT.nSpecLineList = MMLnonT.nPcons ↔ False) ∧ (MMLnonT.nSpecLineList = MMLnonT.nPbaseList1 ↔ False) ∧
      tail45
    let tail43 : Prop :=
      (MMLnonT.nStructName = MMLnonT.nMultOps ↔ False) ∧ (MMLnonT.nStructName = MMLnonT.nModPath ↔ False) ∧
      (MMLnonT.nStructName = MMLnonT.nListOps ↔ False) ∧ (MMLnonT.nStructName = MMLnonT.nLetDecs ↔ False) ∧
      (MMLnonT.nStructName = MMLnonT.nLetDec ↔ False) ∧ (MMLnonT.nStructName = MMLnonT.nFQV ↔ False) ∧
      (MMLnonT.nStructName = MMLnonT.nFDecl ↔ False) ∧ (MMLnonT.nStructName = MMLnonT.nEtyped ↔ False) ∧
      (MMLnonT.nStructName = MMLnonT.nEtuple ↔ False) ∧ (MMLnonT.nStructName = MMLnonT.nEseq ↔ False) ∧
      (MMLnonT.nStructName = MMLnonT.nErel ↔ False) ∧ (MMLnonT.nStructName = MMLnonT.nEmult ↔ False) ∧
      (MMLnonT.nStructName = MMLnonT.nElogicOR ↔ False) ∧ (MMLnonT.nStructName = MMLnonT.nElogicAND ↔ False) ∧
      (MMLnonT.nStructName = MMLnonT.nEliteral ↔ False) ∧ (MMLnonT.nStructName = MMLnonT.nElistop ↔ False) ∧
      (MMLnonT.nStructName = MMLnonT.nElist2 ↔ False) ∧ (MMLnonT.nStructName = MMLnonT.nElist1 ↔ False) ∧
      (MMLnonT.nStructName = MMLnonT.nEhandle ↔ False) ∧ (MMLnonT.nStructName = MMLnonT.nEcomp ↔ False) ∧
      (MMLnonT.nStructName = MMLnonT.nEbefore ↔ False) ∧ (MMLnonT.nStructName = MMLnonT.nEbase ↔ False) ∧
      (MMLnonT.nStructName = MMLnonT.nEapp ↔ False) ∧ (MMLnonT.nStructName = MMLnonT.nEadd ↔ False) ∧
      (MMLnonT.nStructName = MMLnonT.nE ↔ False) ∧ (MMLnonT.nStructName = MMLnonT.nDtypeDecls ↔ False) ∧
      (MMLnonT.nStructName = MMLnonT.nDtypeDecl ↔ False) ∧ (MMLnonT.nStructName = MMLnonT.nDtypeCons ↔ False) ∧
      (MMLnonT.nStructName = MMLnonT.nDecls ↔ False) ∧ (MMLnonT.nStructName = MMLnonT.nDecl ↔ False) ∧
      (MMLnonT.nStructName = MMLnonT.nDconstructor ↔ False) ∧ (MMLnonT.nStructName = MMLnonT.nDType ↔ False) ∧
      (MMLnonT.nStructName = MMLnonT.nConstructorName ↔ False) ∧ (MMLnonT.nStructName = MMLnonT.nCompOps ↔ False) ∧
      (MMLnonT.nStructName = MMLnonT.nAndFDecls ↔ False) ∧ (MMLnonT.nStructName = MMLnonT.nAddOps ↔ False) ∧
      (MMLnonT.nSpecLineList = MMLnonT.nStructName ↔ False) ∧ (MMLnonT.nSpecLine = MMLnonT.nStructName ↔ False) ∧
      (MMLnonT.nSignatureValue = MMLnonT.nStructName ↔ False) ∧ (MMLnonT.nRelOps = MMLnonT.nStructName ↔ False) ∧
      (MMLnonT.nPtuple = MMLnonT.nStructName ↔ False) ∧ (MMLnonT.nPcons = MMLnonT.nStructName ↔ False) ∧
      (MMLnonT.nPbaseList1 = MMLnonT.nStructName ↔ False) ∧ (MMLnonT.nPbase = MMLnonT.nStructName ↔ False) ∧
      (MMLnonT.nPatternList = MMLnonT.nStructName ↔ False) ∧ (MMLnonT.nPattern = MMLnonT.nStructName ↔ False) ∧
      (MMLnonT.nPas = MMLnonT.nStructName ↔ False) ∧ (MMLnonT.nPapp = MMLnonT.nStructName ↔ False) ∧
      (MMLnonT.nPType = MMLnonT.nStructName ↔ False) ∧ (MMLnonT.nPTbase = MMLnonT.nStructName ↔ False) ∧
      tail44
    let tail42 : Prop :=
      (MMLnonT.nEtuple = MMLnonT.nStructure ↔ False) ∧ (MMLnonT.nEseq = MMLnonT.nStructure ↔ False) ∧
      (MMLnonT.nErel = MMLnonT.nStructure ↔ False) ∧ (MMLnonT.nEmult = MMLnonT.nStructure ↔ False) ∧
      (MMLnonT.nElogicOR = MMLnonT.nStructure ↔ False) ∧ (MMLnonT.nElogicAND = MMLnonT.nStructure ↔ False) ∧
      (MMLnonT.nEliteral = MMLnonT.nStructure ↔ False) ∧ (MMLnonT.nElistop = MMLnonT.nStructure ↔ False) ∧
      (MMLnonT.nElist2 = MMLnonT.nStructure ↔ False) ∧ (MMLnonT.nElist1 = MMLnonT.nStructure ↔ False) ∧
      (MMLnonT.nEhandle = MMLnonT.nStructure ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nStructure ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nStructure ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nStructure ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nStructure ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nStructure ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nStructure ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nStructure ↔ False) ∧
      (MMLnonT.nDtypeDecl = MMLnonT.nStructure ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nStructure ↔ False) ∧
      (MMLnonT.nDecls = MMLnonT.nStructure ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nStructure ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nStructure ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nStructure ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nStructure ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nStructure ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nStructure ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nStructure ↔ False) ∧
      (MMLnonT.nStructName = MMLnonT.nSpecLineList ↔ False) ∧ (MMLnonT.nStructName = MMLnonT.nSpecLine ↔ False) ∧
      (MMLnonT.nStructName = MMLnonT.nSignatureValue ↔ False) ∧ (MMLnonT.nStructName = MMLnonT.nRelOps ↔ False) ∧
      (MMLnonT.nStructName = MMLnonT.nPtuple ↔ False) ∧ (MMLnonT.nStructName = MMLnonT.nPcons ↔ False) ∧
      (MMLnonT.nStructName = MMLnonT.nPbaseList1 ↔ False) ∧ (MMLnonT.nStructName = MMLnonT.nPbase ↔ False) ∧
      (MMLnonT.nStructName = MMLnonT.nPatternList ↔ False) ∧ (MMLnonT.nStructName = MMLnonT.nPattern ↔ False) ∧
      (MMLnonT.nStructName = MMLnonT.nPas ↔ False) ∧ (MMLnonT.nStructName = MMLnonT.nPapp ↔ False) ∧
      (MMLnonT.nStructName = MMLnonT.nPType ↔ False) ∧ (MMLnonT.nStructName = MMLnonT.nPTbase ↔ False) ∧
      (MMLnonT.nStructName = MMLnonT.nPEsfx ↔ False) ∧ (MMLnonT.nStructName = MMLnonT.nPEs ↔ False) ∧
      (MMLnonT.nStructName = MMLnonT.nPE ↔ False) ∧ (MMLnonT.nStructName = MMLnonT.nPConApp ↔ False) ∧
      (MMLnonT.nStructName = MMLnonT.nOptionalSignatureAscription ↔ False) ∧ (MMLnonT.nStructName = MMLnonT.nOptTypEqn ↔ False) ∧
      (MMLnonT.nStructName = MMLnonT.nOpID ↔ False) ∧ (MMLnonT.nStructName = MMLnonT.nNonETopLevelDecs ↔ False) ∧
      tail43
    let tail41 : Prop :=
      (MMLnonT.nStructure = MMLnonT.nElist1 ↔ False) ∧ (MMLnonT.nStructure = MMLnonT.nEhandle ↔ False) ∧
      (MMLnonT.nStructure = MMLnonT.nEcomp ↔ False) ∧ (MMLnonT.nStructure = MMLnonT.nEbefore ↔ False) ∧
      (MMLnonT.nStructure = MMLnonT.nEbase ↔ False) ∧ (MMLnonT.nStructure = MMLnonT.nEapp ↔ False) ∧
      (MMLnonT.nStructure = MMLnonT.nEadd ↔ False) ∧ (MMLnonT.nStructure = MMLnonT.nE ↔ False) ∧
      (MMLnonT.nStructure = MMLnonT.nDtypeDecls ↔ False) ∧ (MMLnonT.nStructure = MMLnonT.nDtypeDecl ↔ False) ∧
      (MMLnonT.nStructure = MMLnonT.nDtypeCons ↔ False) ∧ (MMLnonT.nStructure = MMLnonT.nDecls ↔ False) ∧
      (MMLnonT.nStructure = MMLnonT.nDecl ↔ False) ∧ (MMLnonT.nStructure = MMLnonT.nDconstructor ↔ False) ∧
      (MMLnonT.nStructure = MMLnonT.nDType ↔ False) ∧ (MMLnonT.nStructure = MMLnonT.nConstructorName ↔ False) ∧
      (MMLnonT.nStructure = MMLnonT.nCompOps ↔ False) ∧ (MMLnonT.nStructure = MMLnonT.nAndFDecls ↔ False) ∧
      (MMLnonT.nStructure = MMLnonT.nAddOps ↔ False) ∧ (MMLnonT.nStructName = MMLnonT.nStructure ↔ False) ∧
      (MMLnonT.nSpecLineList = MMLnonT.nStructure ↔ False) ∧ (MMLnonT.nSpecLine = MMLnonT.nStructure ↔ False) ∧
      (MMLnonT.nSignatureValue = MMLnonT.nStructure ↔ False) ∧ (MMLnonT.nRelOps = MMLnonT.nStructure ↔ False) ∧
      (MMLnonT.nPtuple = MMLnonT.nStructure ↔ False) ∧ (MMLnonT.nPcons = MMLnonT.nStructure ↔ False) ∧
      (MMLnonT.nPbaseList1 = MMLnonT.nStructure ↔ False) ∧ (MMLnonT.nPbase = MMLnonT.nStructure ↔ False) ∧
      (MMLnonT.nPatternList = MMLnonT.nStructure ↔ False) ∧ (MMLnonT.nPattern = MMLnonT.nStructure ↔ False) ∧
      (MMLnonT.nPas = MMLnonT.nStructure ↔ False) ∧ (MMLnonT.nPapp = MMLnonT.nStructure ↔ False) ∧
      (MMLnonT.nPType = MMLnonT.nStructure ↔ False) ∧ (MMLnonT.nPTbase = MMLnonT.nStructure ↔ False) ∧
      (MMLnonT.nPEsfx = MMLnonT.nStructure ↔ False) ∧ (MMLnonT.nPEs = MMLnonT.nStructure ↔ False) ∧
      (MMLnonT.nPE = MMLnonT.nStructure ↔ False) ∧ (MMLnonT.nPConApp = MMLnonT.nStructure ↔ False) ∧
      (MMLnonT.nOptionalSignatureAscription = MMLnonT.nStructure ↔ False) ∧ (MMLnonT.nOptTypEqn = MMLnonT.nStructure ↔ False) ∧
      (MMLnonT.nOpID = MMLnonT.nStructure ↔ False) ∧ (MMLnonT.nNonETopLevelDecs = MMLnonT.nStructure ↔ False) ∧
      (MMLnonT.nMultOps = MMLnonT.nStructure ↔ False) ∧ (MMLnonT.nModPath = MMLnonT.nStructure ↔ False) ∧
      (MMLnonT.nListOps = MMLnonT.nStructure ↔ False) ∧ (MMLnonT.nLetDecs = MMLnonT.nStructure ↔ False) ∧
      (MMLnonT.nLetDec = MMLnonT.nStructure ↔ False) ∧ (MMLnonT.nFQV = MMLnonT.nStructure ↔ False) ∧
      (MMLnonT.nFDecl = MMLnonT.nStructure ↔ False) ∧ (MMLnonT.nEtyped = MMLnonT.nStructure ↔ False) ∧
      tail42
    let tail40 : Prop :=
      (MMLnonT.nDtypeDecl = MMLnonT.nTbase ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nTbase ↔ False) ∧
      (MMLnonT.nDecls = MMLnonT.nTbase ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nTbase ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nTbase ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nTbase ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nTbase ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nTbase ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nTbase ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nTbase ↔ False) ∧
      (MMLnonT.nStructure = MMLnonT.nStructName ↔ False) ∧ (MMLnonT.nStructure = MMLnonT.nSpecLineList ↔ False) ∧
      (MMLnonT.nStructure = MMLnonT.nSpecLine ↔ False) ∧ (MMLnonT.nStructure = MMLnonT.nSignatureValue ↔ False) ∧
      (MMLnonT.nStructure = MMLnonT.nRelOps ↔ False) ∧ (MMLnonT.nStructure = MMLnonT.nPtuple ↔ False) ∧
      (MMLnonT.nStructure = MMLnonT.nPcons ↔ False) ∧ (MMLnonT.nStructure = MMLnonT.nPbaseList1 ↔ False) ∧
      (MMLnonT.nStructure = MMLnonT.nPbase ↔ False) ∧ (MMLnonT.nStructure = MMLnonT.nPatternList ↔ False) ∧
      (MMLnonT.nStructure = MMLnonT.nPattern ↔ False) ∧ (MMLnonT.nStructure = MMLnonT.nPas ↔ False) ∧
      (MMLnonT.nStructure = MMLnonT.nPapp ↔ False) ∧ (MMLnonT.nStructure = MMLnonT.nPType ↔ False) ∧
      (MMLnonT.nStructure = MMLnonT.nPTbase ↔ False) ∧ (MMLnonT.nStructure = MMLnonT.nPEsfx ↔ False) ∧
      (MMLnonT.nStructure = MMLnonT.nPEs ↔ False) ∧ (MMLnonT.nStructure = MMLnonT.nPE ↔ False) ∧
      (MMLnonT.nStructure = MMLnonT.nPConApp ↔ False) ∧ (MMLnonT.nStructure = MMLnonT.nOptionalSignatureAscription ↔ False) ∧
      (MMLnonT.nStructure = MMLnonT.nOptTypEqn ↔ False) ∧ (MMLnonT.nStructure = MMLnonT.nOpID ↔ False) ∧
      (MMLnonT.nStructure = MMLnonT.nNonETopLevelDecs ↔ False) ∧ (MMLnonT.nStructure = MMLnonT.nMultOps ↔ False) ∧
      (MMLnonT.nStructure = MMLnonT.nModPath ↔ False) ∧ (MMLnonT.nStructure = MMLnonT.nListOps ↔ False) ∧
      (MMLnonT.nStructure = MMLnonT.nLetDecs ↔ False) ∧ (MMLnonT.nStructure = MMLnonT.nLetDec ↔ False) ∧
      (MMLnonT.nStructure = MMLnonT.nFQV ↔ False) ∧ (MMLnonT.nStructure = MMLnonT.nFDecl ↔ False) ∧
      (MMLnonT.nStructure = MMLnonT.nEtyped ↔ False) ∧ (MMLnonT.nStructure = MMLnonT.nEtuple ↔ False) ∧
      (MMLnonT.nStructure = MMLnonT.nEseq ↔ False) ∧ (MMLnonT.nStructure = MMLnonT.nErel ↔ False) ∧
      (MMLnonT.nStructure = MMLnonT.nEmult ↔ False) ∧ (MMLnonT.nStructure = MMLnonT.nElogicOR ↔ False) ∧
      (MMLnonT.nStructure = MMLnonT.nElogicAND ↔ False) ∧ (MMLnonT.nStructure = MMLnonT.nEliteral ↔ False) ∧
      (MMLnonT.nStructure = MMLnonT.nElistop ↔ False) ∧ (MMLnonT.nStructure = MMLnonT.nElist2 ↔ False) ∧
      tail41
    let tail39 : Prop :=
      (MMLnonT.nStructure = MMLnonT.nTbase ↔ False) ∧ (MMLnonT.nStructName = MMLnonT.nTbase ↔ False) ∧
      (MMLnonT.nSpecLineList = MMLnonT.nTbase ↔ False) ∧ (MMLnonT.nSpecLine = MMLnonT.nTbase ↔ False) ∧
      (MMLnonT.nSignatureValue = MMLnonT.nTbase ↔ False) ∧ (MMLnonT.nRelOps = MMLnonT.nTbase ↔ False) ∧
      (MMLnonT.nPtuple = MMLnonT.nTbase ↔ False) ∧ (MMLnonT.nPcons = MMLnonT.nTbase ↔ False) ∧
      (MMLnonT.nPbaseList1 = MMLnonT.nTbase ↔ False) ∧ (MMLnonT.nPbase = MMLnonT.nTbase ↔ False) ∧
      (MMLnonT.nPatternList = MMLnonT.nTbase ↔ False) ∧ (MMLnonT.nPattern = MMLnonT.nTbase ↔ False) ∧
      (MMLnonT.nPas = MMLnonT.nTbase ↔ False) ∧ (MMLnonT.nPapp = MMLnonT.nTbase ↔ False) ∧
      (MMLnonT.nPType = MMLnonT.nTbase ↔ False) ∧ (MMLnonT.nPTbase = MMLnonT.nTbase ↔ False) ∧
      (MMLnonT.nPEsfx = MMLnonT.nTbase ↔ False) ∧ (MMLnonT.nPEs = MMLnonT.nTbase ↔ False) ∧
      (MMLnonT.nPE = MMLnonT.nTbase ↔ False) ∧ (MMLnonT.nPConApp = MMLnonT.nTbase ↔ False) ∧
      (MMLnonT.nOptionalSignatureAscription = MMLnonT.nTbase ↔ False) ∧ (MMLnonT.nOptTypEqn = MMLnonT.nTbase ↔ False) ∧
      (MMLnonT.nOpID = MMLnonT.nTbase ↔ False) ∧ (MMLnonT.nNonETopLevelDecs = MMLnonT.nTbase ↔ False) ∧
      (MMLnonT.nMultOps = MMLnonT.nTbase ↔ False) ∧ (MMLnonT.nModPath = MMLnonT.nTbase ↔ False) ∧
      (MMLnonT.nListOps = MMLnonT.nTbase ↔ False) ∧ (MMLnonT.nLetDecs = MMLnonT.nTbase ↔ False) ∧
      (MMLnonT.nLetDec = MMLnonT.nTbase ↔ False) ∧ (MMLnonT.nFQV = MMLnonT.nTbase ↔ False) ∧
      (MMLnonT.nFDecl = MMLnonT.nTbase ↔ False) ∧ (MMLnonT.nEtyped = MMLnonT.nTbase ↔ False) ∧
      (MMLnonT.nEtuple = MMLnonT.nTbase ↔ False) ∧ (MMLnonT.nEseq = MMLnonT.nTbase ↔ False) ∧
      (MMLnonT.nErel = MMLnonT.nTbase ↔ False) ∧ (MMLnonT.nEmult = MMLnonT.nTbase ↔ False) ∧
      (MMLnonT.nElogicOR = MMLnonT.nTbase ↔ False) ∧ (MMLnonT.nElogicAND = MMLnonT.nTbase ↔ False) ∧
      (MMLnonT.nEliteral = MMLnonT.nTbase ↔ False) ∧ (MMLnonT.nElistop = MMLnonT.nTbase ↔ False) ∧
      (MMLnonT.nElist2 = MMLnonT.nTbase ↔ False) ∧ (MMLnonT.nElist1 = MMLnonT.nTbase ↔ False) ∧
      (MMLnonT.nEhandle = MMLnonT.nTbase ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nTbase ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nTbase ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nTbase ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nTbase ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nTbase ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nTbase ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nTbase ↔ False) ∧
      tail40
    let tail38 : Prop :=
      (MMLnonT.nTbase = MMLnonT.nPatternList ↔ False) ∧ (MMLnonT.nTbase = MMLnonT.nPattern ↔ False) ∧
      (MMLnonT.nTbase = MMLnonT.nPas ↔ False) ∧ (MMLnonT.nTbase = MMLnonT.nPapp ↔ False) ∧
      (MMLnonT.nTbase = MMLnonT.nPType ↔ False) ∧ (MMLnonT.nTbase = MMLnonT.nPTbase ↔ False) ∧
      (MMLnonT.nTbase = MMLnonT.nPEsfx ↔ False) ∧ (MMLnonT.nTbase = MMLnonT.nPEs ↔ False) ∧
      (MMLnonT.nTbase = MMLnonT.nPE ↔ False) ∧ (MMLnonT.nTbase = MMLnonT.nPConApp ↔ False) ∧
      (MMLnonT.nTbase = MMLnonT.nOptionalSignatureAscription ↔ False) ∧ (MMLnonT.nTbase = MMLnonT.nOptTypEqn ↔ False) ∧
      (MMLnonT.nTbase = MMLnonT.nOpID ↔ False) ∧ (MMLnonT.nTbase = MMLnonT.nNonETopLevelDecs ↔ False) ∧
      (MMLnonT.nTbase = MMLnonT.nMultOps ↔ False) ∧ (MMLnonT.nTbase = MMLnonT.nModPath ↔ False) ∧
      (MMLnonT.nTbase = MMLnonT.nListOps ↔ False) ∧ (MMLnonT.nTbase = MMLnonT.nLetDecs ↔ False) ∧
      (MMLnonT.nTbase = MMLnonT.nLetDec ↔ False) ∧ (MMLnonT.nTbase = MMLnonT.nFQV ↔ False) ∧
      (MMLnonT.nTbase = MMLnonT.nFDecl ↔ False) ∧ (MMLnonT.nTbase = MMLnonT.nEtyped ↔ False) ∧
      (MMLnonT.nTbase = MMLnonT.nEtuple ↔ False) ∧ (MMLnonT.nTbase = MMLnonT.nEseq ↔ False) ∧
      (MMLnonT.nTbase = MMLnonT.nErel ↔ False) ∧ (MMLnonT.nTbase = MMLnonT.nEmult ↔ False) ∧
      (MMLnonT.nTbase = MMLnonT.nElogicOR ↔ False) ∧ (MMLnonT.nTbase = MMLnonT.nElogicAND ↔ False) ∧
      (MMLnonT.nTbase = MMLnonT.nEliteral ↔ False) ∧ (MMLnonT.nTbase = MMLnonT.nElistop ↔ False) ∧
      (MMLnonT.nTbase = MMLnonT.nElist2 ↔ False) ∧ (MMLnonT.nTbase = MMLnonT.nElist1 ↔ False) ∧
      (MMLnonT.nTbase = MMLnonT.nEhandle ↔ False) ∧ (MMLnonT.nTbase = MMLnonT.nEcomp ↔ False) ∧
      (MMLnonT.nTbase = MMLnonT.nEbefore ↔ False) ∧ (MMLnonT.nTbase = MMLnonT.nEbase ↔ False) ∧
      (MMLnonT.nTbase = MMLnonT.nEapp ↔ False) ∧ (MMLnonT.nTbase = MMLnonT.nEadd ↔ False) ∧
      (MMLnonT.nTbase = MMLnonT.nE ↔ False) ∧ (MMLnonT.nTbase = MMLnonT.nDtypeDecls ↔ False) ∧
      (MMLnonT.nTbase = MMLnonT.nDtypeDecl ↔ False) ∧ (MMLnonT.nTbase = MMLnonT.nDtypeCons ↔ False) ∧
      (MMLnonT.nTbase = MMLnonT.nDecls ↔ False) ∧ (MMLnonT.nTbase = MMLnonT.nDecl ↔ False) ∧
      (MMLnonT.nTbase = MMLnonT.nDconstructor ↔ False) ∧ (MMLnonT.nTbase = MMLnonT.nDType ↔ False) ∧
      (MMLnonT.nTbase = MMLnonT.nConstructorName ↔ False) ∧ (MMLnonT.nTbase = MMLnonT.nCompOps ↔ False) ∧
      (MMLnonT.nTbase = MMLnonT.nAndFDecls ↔ False) ∧ (MMLnonT.nTbase = MMLnonT.nAddOps ↔ False) ∧
      tail39
    let tail37 : Prop :=
      (MMLnonT.nOptionalSignatureAscription = MMLnonT.nTbaseList ↔ False) ∧ (MMLnonT.nOptTypEqn = MMLnonT.nTbaseList ↔ False) ∧
      (MMLnonT.nOpID = MMLnonT.nTbaseList ↔ False) ∧ (MMLnonT.nNonETopLevelDecs = MMLnonT.nTbaseList ↔ False) ∧
      (MMLnonT.nMultOps = MMLnonT.nTbaseList ↔ False) ∧ (MMLnonT.nModPath = MMLnonT.nTbaseList ↔ False) ∧
      (MMLnonT.nListOps = MMLnonT.nTbaseList ↔ False) ∧ (MMLnonT.nLetDecs = MMLnonT.nTbaseList ↔ False) ∧
      (MMLnonT.nLetDec = MMLnonT.nTbaseList ↔ False) ∧ (MMLnonT.nFQV = MMLnonT.nTbaseList ↔ False) ∧
      (MMLnonT.nFDecl = MMLnonT.nTbaseList ↔ False) ∧ (MMLnonT.nEtyped = MMLnonT.nTbaseList ↔ False) ∧
      (MMLnonT.nEtuple = MMLnonT.nTbaseList ↔ False) ∧ (MMLnonT.nEseq = MMLnonT.nTbaseList ↔ False) ∧
      (MMLnonT.nErel = MMLnonT.nTbaseList ↔ False) ∧ (MMLnonT.nEmult = MMLnonT.nTbaseList ↔ False) ∧
      (MMLnonT.nElogicOR = MMLnonT.nTbaseList ↔ False) ∧ (MMLnonT.nElogicAND = MMLnonT.nTbaseList ↔ False) ∧
      (MMLnonT.nEliteral = MMLnonT.nTbaseList ↔ False) ∧ (MMLnonT.nElistop = MMLnonT.nTbaseList ↔ False) ∧
      (MMLnonT.nElist2 = MMLnonT.nTbaseList ↔ False) ∧ (MMLnonT.nElist1 = MMLnonT.nTbaseList ↔ False) ∧
      (MMLnonT.nEhandle = MMLnonT.nTbaseList ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nTbaseList ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nTbaseList ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nTbaseList ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nTbaseList ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nTbaseList ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nTbaseList ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nTbaseList ↔ False) ∧
      (MMLnonT.nDtypeDecl = MMLnonT.nTbaseList ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nTbaseList ↔ False) ∧
      (MMLnonT.nDecls = MMLnonT.nTbaseList ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nTbaseList ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nTbaseList ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nTbaseList ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nTbaseList ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nTbaseList ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nTbaseList ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nTbaseList ↔ False) ∧
      (MMLnonT.nTbase = MMLnonT.nStructure ↔ False) ∧ (MMLnonT.nTbase = MMLnonT.nStructName ↔ False) ∧
      (MMLnonT.nTbase = MMLnonT.nSpecLineList ↔ False) ∧ (MMLnonT.nTbase = MMLnonT.nSpecLine ↔ False) ∧
      (MMLnonT.nTbase = MMLnonT.nSignatureValue ↔ False) ∧ (MMLnonT.nTbase = MMLnonT.nRelOps ↔ False) ∧
      (MMLnonT.nTbase = MMLnonT.nPtuple ↔ False) ∧ (MMLnonT.nTbase = MMLnonT.nPcons ↔ False) ∧
      (MMLnonT.nTbase = MMLnonT.nPbaseList1 ↔ False) ∧ (MMLnonT.nTbase = MMLnonT.nPbase ↔ False) ∧
      tail38
    let tail36 : Prop :=
      (MMLnonT.nTbaseList = MMLnonT.nEtyped ↔ False) ∧ (MMLnonT.nTbaseList = MMLnonT.nEtuple ↔ False) ∧
      (MMLnonT.nTbaseList = MMLnonT.nEseq ↔ False) ∧ (MMLnonT.nTbaseList = MMLnonT.nErel ↔ False) ∧
      (MMLnonT.nTbaseList = MMLnonT.nEmult ↔ False) ∧ (MMLnonT.nTbaseList = MMLnonT.nElogicOR ↔ False) ∧
      (MMLnonT.nTbaseList = MMLnonT.nElogicAND ↔ False) ∧ (MMLnonT.nTbaseList = MMLnonT.nEliteral ↔ False) ∧
      (MMLnonT.nTbaseList = MMLnonT.nElistop ↔ False) ∧ (MMLnonT.nTbaseList = MMLnonT.nElist2 ↔ False) ∧
      (MMLnonT.nTbaseList = MMLnonT.nElist1 ↔ False) ∧ (MMLnonT.nTbaseList = MMLnonT.nEhandle ↔ False) ∧
      (MMLnonT.nTbaseList = MMLnonT.nEcomp ↔ False) ∧ (MMLnonT.nTbaseList = MMLnonT.nEbefore ↔ False) ∧
      (MMLnonT.nTbaseList = MMLnonT.nEbase ↔ False) ∧ (MMLnonT.nTbaseList = MMLnonT.nEapp ↔ False) ∧
      (MMLnonT.nTbaseList = MMLnonT.nEadd ↔ False) ∧ (MMLnonT.nTbaseList = MMLnonT.nE ↔ False) ∧
      (MMLnonT.nTbaseList = MMLnonT.nDtypeDecls ↔ False) ∧ (MMLnonT.nTbaseList = MMLnonT.nDtypeDecl ↔ False) ∧
      (MMLnonT.nTbaseList = MMLnonT.nDtypeCons ↔ False) ∧ (MMLnonT.nTbaseList = MMLnonT.nDecls ↔ False) ∧
      (MMLnonT.nTbaseList = MMLnonT.nDecl ↔ False) ∧ (MMLnonT.nTbaseList = MMLnonT.nDconstructor ↔ False) ∧
      (MMLnonT.nTbaseList = MMLnonT.nDType ↔ False) ∧ (MMLnonT.nTbaseList = MMLnonT.nConstructorName ↔ False) ∧
      (MMLnonT.nTbaseList = MMLnonT.nCompOps ↔ False) ∧ (MMLnonT.nTbaseList = MMLnonT.nAndFDecls ↔ False) ∧
      (MMLnonT.nTbaseList = MMLnonT.nAddOps ↔ False) ∧ (MMLnonT.nTbase = MMLnonT.nTbaseList ↔ False) ∧
      (MMLnonT.nStructure = MMLnonT.nTbaseList ↔ False) ∧ (MMLnonT.nStructName = MMLnonT.nTbaseList ↔ False) ∧
      (MMLnonT.nSpecLineList = MMLnonT.nTbaseList ↔ False) ∧ (MMLnonT.nSpecLine = MMLnonT.nTbaseList ↔ False) ∧
      (MMLnonT.nSignatureValue = MMLnonT.nTbaseList ↔ False) ∧ (MMLnonT.nRelOps = MMLnonT.nTbaseList ↔ False) ∧
      (MMLnonT.nPtuple = MMLnonT.nTbaseList ↔ False) ∧ (MMLnonT.nPcons = MMLnonT.nTbaseList ↔ False) ∧
      (MMLnonT.nPbaseList1 = MMLnonT.nTbaseList ↔ False) ∧ (MMLnonT.nPbase = MMLnonT.nTbaseList ↔ False) ∧
      (MMLnonT.nPatternList = MMLnonT.nTbaseList ↔ False) ∧ (MMLnonT.nPattern = MMLnonT.nTbaseList ↔ False) ∧
      (MMLnonT.nPas = MMLnonT.nTbaseList ↔ False) ∧ (MMLnonT.nPapp = MMLnonT.nTbaseList ↔ False) ∧
      (MMLnonT.nPType = MMLnonT.nTbaseList ↔ False) ∧ (MMLnonT.nPTbase = MMLnonT.nTbaseList ↔ False) ∧
      (MMLnonT.nPEsfx = MMLnonT.nTbaseList ↔ False) ∧ (MMLnonT.nPEs = MMLnonT.nTbaseList ↔ False) ∧
      (MMLnonT.nPE = MMLnonT.nTbaseList ↔ False) ∧ (MMLnonT.nPConApp = MMLnonT.nTbaseList ↔ False) ∧
      tail37
    let tail35 : Prop :=
      (MMLnonT.nEhandle = MMLnonT.nTopLevelDecs ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nTopLevelDecs ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nTopLevelDecs ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nTopLevelDecs ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nTopLevelDecs ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nTopLevelDecs ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nTopLevelDecs ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nTopLevelDecs ↔ False) ∧
      (MMLnonT.nDtypeDecl = MMLnonT.nTopLevelDecs ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nTopLevelDecs ↔ False) ∧
      (MMLnonT.nDecls = MMLnonT.nTopLevelDecs ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nTopLevelDecs ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nTopLevelDecs ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nTopLevelDecs ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nTopLevelDecs ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nTopLevelDecs ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nTopLevelDecs ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nTopLevelDecs ↔ False) ∧
      (MMLnonT.nTbaseList = MMLnonT.nTbase ↔ False) ∧ (MMLnonT.nTbaseList = MMLnonT.nStructure ↔ False) ∧
      (MMLnonT.nTbaseList = MMLnonT.nStructName ↔ False) ∧ (MMLnonT.nTbaseList = MMLnonT.nSpecLineList ↔ False) ∧
      (MMLnonT.nTbaseList = MMLnonT.nSpecLine ↔ False) ∧ (MMLnonT.nTbaseList = MMLnonT.nSignatureValue ↔ False) ∧
      (MMLnonT.nTbaseList = MMLnonT.nRelOps ↔ False) ∧ (MMLnonT.nTbaseList = MMLnonT.nPtuple ↔ False) ∧
      (MMLnonT.nTbaseList = MMLnonT.nPcons ↔ False) ∧ (MMLnonT.nTbaseList = MMLnonT.nPbaseList1 ↔ False) ∧
      (MMLnonT.nTbaseList = MMLnonT.nPbase ↔ False) ∧ (MMLnonT.nTbaseList = MMLnonT.nPatternList ↔ False) ∧
      (MMLnonT.nTbaseList = MMLnonT.nPattern ↔ False) ∧ (MMLnonT.nTbaseList = MMLnonT.nPas ↔ False) ∧
      (MMLnonT.nTbaseList = MMLnonT.nPapp ↔ False) ∧ (MMLnonT.nTbaseList = MMLnonT.nPType ↔ False) ∧
      (MMLnonT.nTbaseList = MMLnonT.nPTbase ↔ False) ∧ (MMLnonT.nTbaseList = MMLnonT.nPEsfx ↔ False) ∧
      (MMLnonT.nTbaseList = MMLnonT.nPEs ↔ False) ∧ (MMLnonT.nTbaseList = MMLnonT.nPE ↔ False) ∧
      (MMLnonT.nTbaseList = MMLnonT.nPConApp ↔ False) ∧ (MMLnonT.nTbaseList = MMLnonT.nOptionalSignatureAscription ↔ False) ∧
      (MMLnonT.nTbaseList = MMLnonT.nOptTypEqn ↔ False) ∧ (MMLnonT.nTbaseList = MMLnonT.nOpID ↔ False) ∧
      (MMLnonT.nTbaseList = MMLnonT.nNonETopLevelDecs ↔ False) ∧ (MMLnonT.nTbaseList = MMLnonT.nMultOps ↔ False) ∧
      (MMLnonT.nTbaseList = MMLnonT.nModPath ↔ False) ∧ (MMLnonT.nTbaseList = MMLnonT.nListOps ↔ False) ∧
      (MMLnonT.nTbaseList = MMLnonT.nLetDecs ↔ False) ∧ (MMLnonT.nTbaseList = MMLnonT.nLetDec ↔ False) ∧
      (MMLnonT.nTbaseList = MMLnonT.nFQV ↔ False) ∧ (MMLnonT.nTbaseList = MMLnonT.nFDecl ↔ False) ∧
      tail36
    let tail34 : Prop :=
      (MMLnonT.nTopLevelDecs = MMLnonT.nDconstructor ↔ False) ∧ (MMLnonT.nTopLevelDecs = MMLnonT.nDType ↔ False) ∧
      (MMLnonT.nTopLevelDecs = MMLnonT.nConstructorName ↔ False) ∧ (MMLnonT.nTopLevelDecs = MMLnonT.nCompOps ↔ False) ∧
      (MMLnonT.nTopLevelDecs = MMLnonT.nAndFDecls ↔ False) ∧ (MMLnonT.nTopLevelDecs = MMLnonT.nAddOps ↔ False) ∧
      (MMLnonT.nTbaseList = MMLnonT.nTopLevelDecs ↔ False) ∧ (MMLnonT.nTbase = MMLnonT.nTopLevelDecs ↔ False) ∧
      (MMLnonT.nStructure = MMLnonT.nTopLevelDecs ↔ False) ∧ (MMLnonT.nStructName = MMLnonT.nTopLevelDecs ↔ False) ∧
      (MMLnonT.nSpecLineList = MMLnonT.nTopLevelDecs ↔ False) ∧ (MMLnonT.nSpecLine = MMLnonT.nTopLevelDecs ↔ False) ∧
      (MMLnonT.nSignatureValue = MMLnonT.nTopLevelDecs ↔ False) ∧ (MMLnonT.nRelOps = MMLnonT.nTopLevelDecs ↔ False) ∧
      (MMLnonT.nPtuple = MMLnonT.nTopLevelDecs ↔ False) ∧ (MMLnonT.nPcons = MMLnonT.nTopLevelDecs ↔ False) ∧
      (MMLnonT.nPbaseList1 = MMLnonT.nTopLevelDecs ↔ False) ∧ (MMLnonT.nPbase = MMLnonT.nTopLevelDecs ↔ False) ∧
      (MMLnonT.nPatternList = MMLnonT.nTopLevelDecs ↔ False) ∧ (MMLnonT.nPattern = MMLnonT.nTopLevelDecs ↔ False) ∧
      (MMLnonT.nPas = MMLnonT.nTopLevelDecs ↔ False) ∧ (MMLnonT.nPapp = MMLnonT.nTopLevelDecs ↔ False) ∧
      (MMLnonT.nPType = MMLnonT.nTopLevelDecs ↔ False) ∧ (MMLnonT.nPTbase = MMLnonT.nTopLevelDecs ↔ False) ∧
      (MMLnonT.nPEsfx = MMLnonT.nTopLevelDecs ↔ False) ∧ (MMLnonT.nPEs = MMLnonT.nTopLevelDecs ↔ False) ∧
      (MMLnonT.nPE = MMLnonT.nTopLevelDecs ↔ False) ∧ (MMLnonT.nPConApp = MMLnonT.nTopLevelDecs ↔ False) ∧
      (MMLnonT.nOptionalSignatureAscription = MMLnonT.nTopLevelDecs ↔ False) ∧ (MMLnonT.nOptTypEqn = MMLnonT.nTopLevelDecs ↔ False) ∧
      (MMLnonT.nOpID = MMLnonT.nTopLevelDecs ↔ False) ∧ (MMLnonT.nNonETopLevelDecs = MMLnonT.nTopLevelDecs ↔ False) ∧
      (MMLnonT.nMultOps = MMLnonT.nTopLevelDecs ↔ False) ∧ (MMLnonT.nModPath = MMLnonT.nTopLevelDecs ↔ False) ∧
      (MMLnonT.nListOps = MMLnonT.nTopLevelDecs ↔ False) ∧ (MMLnonT.nLetDecs = MMLnonT.nTopLevelDecs ↔ False) ∧
      (MMLnonT.nLetDec = MMLnonT.nTopLevelDecs ↔ False) ∧ (MMLnonT.nFQV = MMLnonT.nTopLevelDecs ↔ False) ∧
      (MMLnonT.nFDecl = MMLnonT.nTopLevelDecs ↔ False) ∧ (MMLnonT.nEtyped = MMLnonT.nTopLevelDecs ↔ False) ∧
      (MMLnonT.nEtuple = MMLnonT.nTopLevelDecs ↔ False) ∧ (MMLnonT.nEseq = MMLnonT.nTopLevelDecs ↔ False) ∧
      (MMLnonT.nErel = MMLnonT.nTopLevelDecs ↔ False) ∧ (MMLnonT.nEmult = MMLnonT.nTopLevelDecs ↔ False) ∧
      (MMLnonT.nElogicOR = MMLnonT.nTopLevelDecs ↔ False) ∧ (MMLnonT.nElogicAND = MMLnonT.nTopLevelDecs ↔ False) ∧
      (MMLnonT.nEliteral = MMLnonT.nTopLevelDecs ↔ False) ∧ (MMLnonT.nElistop = MMLnonT.nTopLevelDecs ↔ False) ∧
      (MMLnonT.nElist2 = MMLnonT.nTopLevelDecs ↔ False) ∧ (MMLnonT.nElist1 = MMLnonT.nTopLevelDecs ↔ False) ∧
      tail35
    let tail33 : Prop :=
      (MMLnonT.nTopLevelDecs = MMLnonT.nSignatureValue ↔ False) ∧ (MMLnonT.nTopLevelDecs = MMLnonT.nRelOps ↔ False) ∧
      (MMLnonT.nTopLevelDecs = MMLnonT.nPtuple ↔ False) ∧ (MMLnonT.nTopLevelDecs = MMLnonT.nPcons ↔ False) ∧
      (MMLnonT.nTopLevelDecs = MMLnonT.nPbaseList1 ↔ False) ∧ (MMLnonT.nTopLevelDecs = MMLnonT.nPbase ↔ False) ∧
      (MMLnonT.nTopLevelDecs = MMLnonT.nPatternList ↔ False) ∧ (MMLnonT.nTopLevelDecs = MMLnonT.nPattern ↔ False) ∧
      (MMLnonT.nTopLevelDecs = MMLnonT.nPas ↔ False) ∧ (MMLnonT.nTopLevelDecs = MMLnonT.nPapp ↔ False) ∧
      (MMLnonT.nTopLevelDecs = MMLnonT.nPType ↔ False) ∧ (MMLnonT.nTopLevelDecs = MMLnonT.nPTbase ↔ False) ∧
      (MMLnonT.nTopLevelDecs = MMLnonT.nPEsfx ↔ False) ∧ (MMLnonT.nTopLevelDecs = MMLnonT.nPEs ↔ False) ∧
      (MMLnonT.nTopLevelDecs = MMLnonT.nPE ↔ False) ∧ (MMLnonT.nTopLevelDecs = MMLnonT.nPConApp ↔ False) ∧
      (MMLnonT.nTopLevelDecs = MMLnonT.nOptionalSignatureAscription ↔ False) ∧ (MMLnonT.nTopLevelDecs = MMLnonT.nOptTypEqn ↔ False) ∧
      (MMLnonT.nTopLevelDecs = MMLnonT.nOpID ↔ False) ∧ (MMLnonT.nTopLevelDecs = MMLnonT.nNonETopLevelDecs ↔ False) ∧
      (MMLnonT.nTopLevelDecs = MMLnonT.nMultOps ↔ False) ∧ (MMLnonT.nTopLevelDecs = MMLnonT.nModPath ↔ False) ∧
      (MMLnonT.nTopLevelDecs = MMLnonT.nListOps ↔ False) ∧ (MMLnonT.nTopLevelDecs = MMLnonT.nLetDecs ↔ False) ∧
      (MMLnonT.nTopLevelDecs = MMLnonT.nLetDec ↔ False) ∧ (MMLnonT.nTopLevelDecs = MMLnonT.nFQV ↔ False) ∧
      (MMLnonT.nTopLevelDecs = MMLnonT.nFDecl ↔ False) ∧ (MMLnonT.nTopLevelDecs = MMLnonT.nEtyped ↔ False) ∧
      (MMLnonT.nTopLevelDecs = MMLnonT.nEtuple ↔ False) ∧ (MMLnonT.nTopLevelDecs = MMLnonT.nEseq ↔ False) ∧
      (MMLnonT.nTopLevelDecs = MMLnonT.nErel ↔ False) ∧ (MMLnonT.nTopLevelDecs = MMLnonT.nEmult ↔ False) ∧
      (MMLnonT.nTopLevelDecs = MMLnonT.nElogicOR ↔ False) ∧ (MMLnonT.nTopLevelDecs = MMLnonT.nElogicAND ↔ False) ∧
      (MMLnonT.nTopLevelDecs = MMLnonT.nEliteral ↔ False) ∧ (MMLnonT.nTopLevelDecs = MMLnonT.nElistop ↔ False) ∧
      (MMLnonT.nTopLevelDecs = MMLnonT.nElist2 ↔ False) ∧ (MMLnonT.nTopLevelDecs = MMLnonT.nElist1 ↔ False) ∧
      (MMLnonT.nTopLevelDecs = MMLnonT.nEhandle ↔ False) ∧ (MMLnonT.nTopLevelDecs = MMLnonT.nEcomp ↔ False) ∧
      (MMLnonT.nTopLevelDecs = MMLnonT.nEbefore ↔ False) ∧ (MMLnonT.nTopLevelDecs = MMLnonT.nEbase ↔ False) ∧
      (MMLnonT.nTopLevelDecs = MMLnonT.nEapp ↔ False) ∧ (MMLnonT.nTopLevelDecs = MMLnonT.nEadd ↔ False) ∧
      (MMLnonT.nTopLevelDecs = MMLnonT.nE ↔ False) ∧ (MMLnonT.nTopLevelDecs = MMLnonT.nDtypeDecls ↔ False) ∧
      (MMLnonT.nTopLevelDecs = MMLnonT.nDtypeDecl ↔ False) ∧ (MMLnonT.nTopLevelDecs = MMLnonT.nDtypeCons ↔ False) ∧
      (MMLnonT.nTopLevelDecs = MMLnonT.nDecls ↔ False) ∧ (MMLnonT.nTopLevelDecs = MMLnonT.nDecl ↔ False) ∧
      tail34
    let tail32 : Prop :=
      (MMLnonT.nPEsfx = MMLnonT.nTyOp ↔ False) ∧ (MMLnonT.nPEs = MMLnonT.nTyOp ↔ False) ∧
      (MMLnonT.nPE = MMLnonT.nTyOp ↔ False) ∧ (MMLnonT.nPConApp = MMLnonT.nTyOp ↔ False) ∧
      (MMLnonT.nOptionalSignatureAscription = MMLnonT.nTyOp ↔ False) ∧ (MMLnonT.nOptTypEqn = MMLnonT.nTyOp ↔ False) ∧
      (MMLnonT.nOpID = MMLnonT.nTyOp ↔ False) ∧ (MMLnonT.nNonETopLevelDecs = MMLnonT.nTyOp ↔ False) ∧
      (MMLnonT.nMultOps = MMLnonT.nTyOp ↔ False) ∧ (MMLnonT.nModPath = MMLnonT.nTyOp ↔ False) ∧
      (MMLnonT.nListOps = MMLnonT.nTyOp ↔ False) ∧ (MMLnonT.nLetDecs = MMLnonT.nTyOp ↔ False) ∧
      (MMLnonT.nLetDec = MMLnonT.nTyOp ↔ False) ∧ (MMLnonT.nFQV = MMLnonT.nTyOp ↔ False) ∧
      (MMLnonT.nFDecl = MMLnonT.nTyOp ↔ False) ∧ (MMLnonT.nEtyped = MMLnonT.nTyOp ↔ False) ∧
      (MMLnonT.nEtuple = MMLnonT.nTyOp ↔ False) ∧ (MMLnonT.nEseq = MMLnonT.nTyOp ↔ False) ∧
      (MMLnonT.nErel = MMLnonT.nTyOp ↔ False) ∧ (MMLnonT.nEmult = MMLnonT.nTyOp ↔ False) ∧
      (MMLnonT.nElogicOR = MMLnonT.nTyOp ↔ False) ∧ (MMLnonT.nElogicAND = MMLnonT.nTyOp ↔ False) ∧
      (MMLnonT.nEliteral = MMLnonT.nTyOp ↔ False) ∧ (MMLnonT.nElistop = MMLnonT.nTyOp ↔ False) ∧
      (MMLnonT.nElist2 = MMLnonT.nTyOp ↔ False) ∧ (MMLnonT.nElist1 = MMLnonT.nTyOp ↔ False) ∧
      (MMLnonT.nEhandle = MMLnonT.nTyOp ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nTyOp ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nTyOp ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nTyOp ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nTyOp ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nTyOp ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nTyOp ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nTyOp ↔ False) ∧
      (MMLnonT.nDtypeDecl = MMLnonT.nTyOp ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nTyOp ↔ False) ∧
      (MMLnonT.nDecls = MMLnonT.nTyOp ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nTyOp ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nTyOp ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nTyOp ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nTyOp ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nTyOp ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nTyOp ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nTyOp ↔ False) ∧
      (MMLnonT.nTopLevelDecs = MMLnonT.nTbaseList ↔ False) ∧ (MMLnonT.nTopLevelDecs = MMLnonT.nTbase ↔ False) ∧
      (MMLnonT.nTopLevelDecs = MMLnonT.nStructure ↔ False) ∧ (MMLnonT.nTopLevelDecs = MMLnonT.nStructName ↔ False) ∧
      (MMLnonT.nTopLevelDecs = MMLnonT.nSpecLineList ↔ False) ∧ (MMLnonT.nTopLevelDecs = MMLnonT.nSpecLine ↔ False) ∧
      tail33
    let tail31 : Prop :=
      (MMLnonT.nTyOp = MMLnonT.nFQV ↔ False) ∧ (MMLnonT.nTyOp = MMLnonT.nFDecl ↔ False) ∧
      (MMLnonT.nTyOp = MMLnonT.nEtyped ↔ False) ∧ (MMLnonT.nTyOp = MMLnonT.nEtuple ↔ False) ∧
      (MMLnonT.nTyOp = MMLnonT.nEseq ↔ False) ∧ (MMLnonT.nTyOp = MMLnonT.nErel ↔ False) ∧
      (MMLnonT.nTyOp = MMLnonT.nEmult ↔ False) ∧ (MMLnonT.nTyOp = MMLnonT.nElogicOR ↔ False) ∧
      (MMLnonT.nTyOp = MMLnonT.nElogicAND ↔ False) ∧ (MMLnonT.nTyOp = MMLnonT.nEliteral ↔ False) ∧
      (MMLnonT.nTyOp = MMLnonT.nElistop ↔ False) ∧ (MMLnonT.nTyOp = MMLnonT.nElist2 ↔ False) ∧
      (MMLnonT.nTyOp = MMLnonT.nElist1 ↔ False) ∧ (MMLnonT.nTyOp = MMLnonT.nEhandle ↔ False) ∧
      (MMLnonT.nTyOp = MMLnonT.nEcomp ↔ False) ∧ (MMLnonT.nTyOp = MMLnonT.nEbefore ↔ False) ∧
      (MMLnonT.nTyOp = MMLnonT.nEbase ↔ False) ∧ (MMLnonT.nTyOp = MMLnonT.nEapp ↔ False) ∧
      (MMLnonT.nTyOp = MMLnonT.nEadd ↔ False) ∧ (MMLnonT.nTyOp = MMLnonT.nE ↔ False) ∧
      (MMLnonT.nTyOp = MMLnonT.nDtypeDecls ↔ False) ∧ (MMLnonT.nTyOp = MMLnonT.nDtypeDecl ↔ False) ∧
      (MMLnonT.nTyOp = MMLnonT.nDtypeCons ↔ False) ∧ (MMLnonT.nTyOp = MMLnonT.nDecls ↔ False) ∧
      (MMLnonT.nTyOp = MMLnonT.nDecl ↔ False) ∧ (MMLnonT.nTyOp = MMLnonT.nDconstructor ↔ False) ∧
      (MMLnonT.nTyOp = MMLnonT.nDType ↔ False) ∧ (MMLnonT.nTyOp = MMLnonT.nConstructorName ↔ False) ∧
      (MMLnonT.nTyOp = MMLnonT.nCompOps ↔ False) ∧ (MMLnonT.nTyOp = MMLnonT.nAndFDecls ↔ False) ∧
      (MMLnonT.nTyOp = MMLnonT.nAddOps ↔ False) ∧ (MMLnonT.nTopLevelDecs = MMLnonT.nTyOp ↔ False) ∧
      (MMLnonT.nTbaseList = MMLnonT.nTyOp ↔ False) ∧ (MMLnonT.nTbase = MMLnonT.nTyOp ↔ False) ∧
      (MMLnonT.nStructure = MMLnonT.nTyOp ↔ False) ∧ (MMLnonT.nStructName = MMLnonT.nTyOp ↔ False) ∧
      (MMLnonT.nSpecLineList = MMLnonT.nTyOp ↔ False) ∧ (MMLnonT.nSpecLine = MMLnonT.nTyOp ↔ False) ∧
      (MMLnonT.nSignatureValue = MMLnonT.nTyOp ↔ False) ∧ (MMLnonT.nRelOps = MMLnonT.nTyOp ↔ False) ∧
      (MMLnonT.nPtuple = MMLnonT.nTyOp ↔ False) ∧ (MMLnonT.nPcons = MMLnonT.nTyOp ↔ False) ∧
      (MMLnonT.nPbaseList1 = MMLnonT.nTyOp ↔ False) ∧ (MMLnonT.nPbase = MMLnonT.nTyOp ↔ False) ∧
      (MMLnonT.nPatternList = MMLnonT.nTyOp ↔ False) ∧ (MMLnonT.nPattern = MMLnonT.nTyOp ↔ False) ∧
      (MMLnonT.nPas = MMLnonT.nTyOp ↔ False) ∧ (MMLnonT.nPapp = MMLnonT.nTyOp ↔ False) ∧
      (MMLnonT.nPType = MMLnonT.nTyOp ↔ False) ∧ (MMLnonT.nPTbase = MMLnonT.nTyOp ↔ False) ∧
      tail32
    let tail30 : Prop :=
      (MMLnonT.nEhandle = MMLnonT.nTyVarList ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nTyVarList ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nTyVarList ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nTyVarList ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nTyVarList ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nTyVarList ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nTyVarList ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nTyVarList ↔ False) ∧
      (MMLnonT.nDtypeDecl = MMLnonT.nTyVarList ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nTyVarList ↔ False) ∧
      (MMLnonT.nDecls = MMLnonT.nTyVarList ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nTyVarList ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nTyVarList ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nTyVarList ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nTyVarList ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nTyVarList ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nTyVarList ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nTyVarList ↔ False) ∧
      (MMLnonT.nTyOp = MMLnonT.nTopLevelDecs ↔ False) ∧ (MMLnonT.nTyOp = MMLnonT.nTbaseList ↔ False) ∧
      (MMLnonT.nTyOp = MMLnonT.nTbase ↔ False) ∧ (MMLnonT.nTyOp = MMLnonT.nStructure ↔ False) ∧
      (MMLnonT.nTyOp = MMLnonT.nStructName ↔ False) ∧ (MMLnonT.nTyOp = MMLnonT.nSpecLineList ↔ False) ∧
      (MMLnonT.nTyOp = MMLnonT.nSpecLine ↔ False) ∧ (MMLnonT.nTyOp = MMLnonT.nSignatureValue ↔ False) ∧
      (MMLnonT.nTyOp = MMLnonT.nRelOps ↔ False) ∧ (MMLnonT.nTyOp = MMLnonT.nPtuple ↔ False) ∧
      (MMLnonT.nTyOp = MMLnonT.nPcons ↔ False) ∧ (MMLnonT.nTyOp = MMLnonT.nPbaseList1 ↔ False) ∧
      (MMLnonT.nTyOp = MMLnonT.nPbase ↔ False) ∧ (MMLnonT.nTyOp = MMLnonT.nPatternList ↔ False) ∧
      (MMLnonT.nTyOp = MMLnonT.nPattern ↔ False) ∧ (MMLnonT.nTyOp = MMLnonT.nPas ↔ False) ∧
      (MMLnonT.nTyOp = MMLnonT.nPapp ↔ False) ∧ (MMLnonT.nTyOp = MMLnonT.nPType ↔ False) ∧
      (MMLnonT.nTyOp = MMLnonT.nPTbase ↔ False) ∧ (MMLnonT.nTyOp = MMLnonT.nPEsfx ↔ False) ∧
      (MMLnonT.nTyOp = MMLnonT.nPEs ↔ False) ∧ (MMLnonT.nTyOp = MMLnonT.nPE ↔ False) ∧
      (MMLnonT.nTyOp = MMLnonT.nPConApp ↔ False) ∧ (MMLnonT.nTyOp = MMLnonT.nOptionalSignatureAscription ↔ False) ∧
      (MMLnonT.nTyOp = MMLnonT.nOptTypEqn ↔ False) ∧ (MMLnonT.nTyOp = MMLnonT.nOpID ↔ False) ∧
      (MMLnonT.nTyOp = MMLnonT.nNonETopLevelDecs ↔ False) ∧ (MMLnonT.nTyOp = MMLnonT.nMultOps ↔ False) ∧
      (MMLnonT.nTyOp = MMLnonT.nModPath ↔ False) ∧ (MMLnonT.nTyOp = MMLnonT.nListOps ↔ False) ∧
      (MMLnonT.nTyOp = MMLnonT.nLetDecs ↔ False) ∧ (MMLnonT.nTyOp = MMLnonT.nLetDec ↔ False) ∧
      tail31
    let tail29 : Prop :=
      (MMLnonT.nTyVarList = MMLnonT.nConstructorName ↔ False) ∧ (MMLnonT.nTyVarList = MMLnonT.nCompOps ↔ False) ∧
      (MMLnonT.nTyVarList = MMLnonT.nAndFDecls ↔ False) ∧ (MMLnonT.nTyVarList = MMLnonT.nAddOps ↔ False) ∧
      (MMLnonT.nTyOp = MMLnonT.nTyVarList ↔ False) ∧ (MMLnonT.nTopLevelDecs = MMLnonT.nTyVarList ↔ False) ∧
      (MMLnonT.nTbaseList = MMLnonT.nTyVarList ↔ False) ∧ (MMLnonT.nTbase = MMLnonT.nTyVarList ↔ False) ∧
      (MMLnonT.nStructure = MMLnonT.nTyVarList ↔ False) ∧ (MMLnonT.nStructName = MMLnonT.nTyVarList ↔ False) ∧
      (MMLnonT.nSpecLineList = MMLnonT.nTyVarList ↔ False) ∧ (MMLnonT.nSpecLine = MMLnonT.nTyVarList ↔ False) ∧
      (MMLnonT.nSignatureValue = MMLnonT.nTyVarList ↔ False) ∧ (MMLnonT.nRelOps = MMLnonT.nTyVarList ↔ False) ∧
      (MMLnonT.nPtuple = MMLnonT.nTyVarList ↔ False) ∧ (MMLnonT.nPcons = MMLnonT.nTyVarList ↔ False) ∧
      (MMLnonT.nPbaseList1 = MMLnonT.nTyVarList ↔ False) ∧ (MMLnonT.nPbase = MMLnonT.nTyVarList ↔ False) ∧
      (MMLnonT.nPatternList = MMLnonT.nTyVarList ↔ False) ∧ (MMLnonT.nPattern = MMLnonT.nTyVarList ↔ False) ∧
      (MMLnonT.nPas = MMLnonT.nTyVarList ↔ False) ∧ (MMLnonT.nPapp = MMLnonT.nTyVarList ↔ False) ∧
      (MMLnonT.nPType = MMLnonT.nTyVarList ↔ False) ∧ (MMLnonT.nPTbase = MMLnonT.nTyVarList ↔ False) ∧
      (MMLnonT.nPEsfx = MMLnonT.nTyVarList ↔ False) ∧ (MMLnonT.nPEs = MMLnonT.nTyVarList ↔ False) ∧
      (MMLnonT.nPE = MMLnonT.nTyVarList ↔ False) ∧ (MMLnonT.nPConApp = MMLnonT.nTyVarList ↔ False) ∧
      (MMLnonT.nOptionalSignatureAscription = MMLnonT.nTyVarList ↔ False) ∧ (MMLnonT.nOptTypEqn = MMLnonT.nTyVarList ↔ False) ∧
      (MMLnonT.nOpID = MMLnonT.nTyVarList ↔ False) ∧ (MMLnonT.nNonETopLevelDecs = MMLnonT.nTyVarList ↔ False) ∧
      (MMLnonT.nMultOps = MMLnonT.nTyVarList ↔ False) ∧ (MMLnonT.nModPath = MMLnonT.nTyVarList ↔ False) ∧
      (MMLnonT.nListOps = MMLnonT.nTyVarList ↔ False) ∧ (MMLnonT.nLetDecs = MMLnonT.nTyVarList ↔ False) ∧
      (MMLnonT.nLetDec = MMLnonT.nTyVarList ↔ False) ∧ (MMLnonT.nFQV = MMLnonT.nTyVarList ↔ False) ∧
      (MMLnonT.nFDecl = MMLnonT.nTyVarList ↔ False) ∧ (MMLnonT.nEtyped = MMLnonT.nTyVarList ↔ False) ∧
      (MMLnonT.nEtuple = MMLnonT.nTyVarList ↔ False) ∧ (MMLnonT.nEseq = MMLnonT.nTyVarList ↔ False) ∧
      (MMLnonT.nErel = MMLnonT.nTyVarList ↔ False) ∧ (MMLnonT.nEmult = MMLnonT.nTyVarList ↔ False) ∧
      (MMLnonT.nElogicOR = MMLnonT.nTyVarList ↔ False) ∧ (MMLnonT.nElogicAND = MMLnonT.nTyVarList ↔ False) ∧
      (MMLnonT.nEliteral = MMLnonT.nTyVarList ↔ False) ∧ (MMLnonT.nElistop = MMLnonT.nTyVarList ↔ False) ∧
      (MMLnonT.nElist2 = MMLnonT.nTyVarList ↔ False) ∧ (MMLnonT.nElist1 = MMLnonT.nTyVarList ↔ False) ∧
      tail30
    let tail28 : Prop :=
      (MMLnonT.nTyVarList = MMLnonT.nPtuple ↔ False) ∧ (MMLnonT.nTyVarList = MMLnonT.nPcons ↔ False) ∧
      (MMLnonT.nTyVarList = MMLnonT.nPbaseList1 ↔ False) ∧ (MMLnonT.nTyVarList = MMLnonT.nPbase ↔ False) ∧
      (MMLnonT.nTyVarList = MMLnonT.nPatternList ↔ False) ∧ (MMLnonT.nTyVarList = MMLnonT.nPattern ↔ False) ∧
      (MMLnonT.nTyVarList = MMLnonT.nPas ↔ False) ∧ (MMLnonT.nTyVarList = MMLnonT.nPapp ↔ False) ∧
      (MMLnonT.nTyVarList = MMLnonT.nPType ↔ False) ∧ (MMLnonT.nTyVarList = MMLnonT.nPTbase ↔ False) ∧
      (MMLnonT.nTyVarList = MMLnonT.nPEsfx ↔ False) ∧ (MMLnonT.nTyVarList = MMLnonT.nPEs ↔ False) ∧
      (MMLnonT.nTyVarList = MMLnonT.nPE ↔ False) ∧ (MMLnonT.nTyVarList = MMLnonT.nPConApp ↔ False) ∧
      (MMLnonT.nTyVarList = MMLnonT.nOptionalSignatureAscription ↔ False) ∧ (MMLnonT.nTyVarList = MMLnonT.nOptTypEqn ↔ False) ∧
      (MMLnonT.nTyVarList = MMLnonT.nOpID ↔ False) ∧ (MMLnonT.nTyVarList = MMLnonT.nNonETopLevelDecs ↔ False) ∧
      (MMLnonT.nTyVarList = MMLnonT.nMultOps ↔ False) ∧ (MMLnonT.nTyVarList = MMLnonT.nModPath ↔ False) ∧
      (MMLnonT.nTyVarList = MMLnonT.nListOps ↔ False) ∧ (MMLnonT.nTyVarList = MMLnonT.nLetDecs ↔ False) ∧
      (MMLnonT.nTyVarList = MMLnonT.nLetDec ↔ False) ∧ (MMLnonT.nTyVarList = MMLnonT.nFQV ↔ False) ∧
      (MMLnonT.nTyVarList = MMLnonT.nFDecl ↔ False) ∧ (MMLnonT.nTyVarList = MMLnonT.nEtyped ↔ False) ∧
      (MMLnonT.nTyVarList = MMLnonT.nEtuple ↔ False) ∧ (MMLnonT.nTyVarList = MMLnonT.nEseq ↔ False) ∧
      (MMLnonT.nTyVarList = MMLnonT.nErel ↔ False) ∧ (MMLnonT.nTyVarList = MMLnonT.nEmult ↔ False) ∧
      (MMLnonT.nTyVarList = MMLnonT.nElogicOR ↔ False) ∧ (MMLnonT.nTyVarList = MMLnonT.nElogicAND ↔ False) ∧
      (MMLnonT.nTyVarList = MMLnonT.nEliteral ↔ False) ∧ (MMLnonT.nTyVarList = MMLnonT.nElistop ↔ False) ∧
      (MMLnonT.nTyVarList = MMLnonT.nElist2 ↔ False) ∧ (MMLnonT.nTyVarList = MMLnonT.nElist1 ↔ False) ∧
      (MMLnonT.nTyVarList = MMLnonT.nEhandle ↔ False) ∧ (MMLnonT.nTyVarList = MMLnonT.nEcomp ↔ False) ∧
      (MMLnonT.nTyVarList = MMLnonT.nEbefore ↔ False) ∧ (MMLnonT.nTyVarList = MMLnonT.nEbase ↔ False) ∧
      (MMLnonT.nTyVarList = MMLnonT.nEapp ↔ False) ∧ (MMLnonT.nTyVarList = MMLnonT.nEadd ↔ False) ∧
      (MMLnonT.nTyVarList = MMLnonT.nE ↔ False) ∧ (MMLnonT.nTyVarList = MMLnonT.nDtypeDecls ↔ False) ∧
      (MMLnonT.nTyVarList = MMLnonT.nDtypeDecl ↔ False) ∧ (MMLnonT.nTyVarList = MMLnonT.nDtypeCons ↔ False) ∧
      (MMLnonT.nTyVarList = MMLnonT.nDecls ↔ False) ∧ (MMLnonT.nTyVarList = MMLnonT.nDecl ↔ False) ∧
      (MMLnonT.nTyVarList = MMLnonT.nDconstructor ↔ False) ∧ (MMLnonT.nTyVarList = MMLnonT.nDType ↔ False) ∧
      tail29
    let tail27 : Prop :=
      (MMLnonT.nOptionalSignatureAscription = MMLnonT.nType ↔ False) ∧ (MMLnonT.nOptTypEqn = MMLnonT.nType ↔ False) ∧
      (MMLnonT.nOpID = MMLnonT.nType ↔ False) ∧ (MMLnonT.nNonETopLevelDecs = MMLnonT.nType ↔ False) ∧
      (MMLnonT.nMultOps = MMLnonT.nType ↔ False) ∧ (MMLnonT.nModPath = MMLnonT.nType ↔ False) ∧
      (MMLnonT.nListOps = MMLnonT.nType ↔ False) ∧ (MMLnonT.nLetDecs = MMLnonT.nType ↔ False) ∧
      (MMLnonT.nLetDec = MMLnonT.nType ↔ False) ∧ (MMLnonT.nFQV = MMLnonT.nType ↔ False) ∧
      (MMLnonT.nFDecl = MMLnonT.nType ↔ False) ∧ (MMLnonT.nEtyped = MMLnonT.nType ↔ False) ∧
      (MMLnonT.nEtuple = MMLnonT.nType ↔ False) ∧ (MMLnonT.nEseq = MMLnonT.nType ↔ False) ∧
      (MMLnonT.nErel = MMLnonT.nType ↔ False) ∧ (MMLnonT.nEmult = MMLnonT.nType ↔ False) ∧
      (MMLnonT.nElogicOR = MMLnonT.nType ↔ False) ∧ (MMLnonT.nElogicAND = MMLnonT.nType ↔ False) ∧
      (MMLnonT.nEliteral = MMLnonT.nType ↔ False) ∧ (MMLnonT.nElistop = MMLnonT.nType ↔ False) ∧
      (MMLnonT.nElist2 = MMLnonT.nType ↔ False) ∧ (MMLnonT.nElist1 = MMLnonT.nType ↔ False) ∧
      (MMLnonT.nEhandle = MMLnonT.nType ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nType ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nType ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nType ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nType ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nType ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nType ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nType ↔ False) ∧
      (MMLnonT.nDtypeDecl = MMLnonT.nType ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nType ↔ False) ∧
      (MMLnonT.nDecls = MMLnonT.nType ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nType ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nType ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nType ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nType ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nType ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nType ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nType ↔ False) ∧
      (MMLnonT.nTyVarList = MMLnonT.nTyOp ↔ False) ∧ (MMLnonT.nTyVarList = MMLnonT.nTopLevelDecs ↔ False) ∧
      (MMLnonT.nTyVarList = MMLnonT.nTbaseList ↔ False) ∧ (MMLnonT.nTyVarList = MMLnonT.nTbase ↔ False) ∧
      (MMLnonT.nTyVarList = MMLnonT.nStructure ↔ False) ∧ (MMLnonT.nTyVarList = MMLnonT.nStructName ↔ False) ∧
      (MMLnonT.nTyVarList = MMLnonT.nSpecLineList ↔ False) ∧ (MMLnonT.nTyVarList = MMLnonT.nSpecLine ↔ False) ∧
      (MMLnonT.nTyVarList = MMLnonT.nSignatureValue ↔ False) ∧ (MMLnonT.nTyVarList = MMLnonT.nRelOps ↔ False) ∧
      tail28
    let tail26 : Prop :=
      (MMLnonT.nType = MMLnonT.nEmult ↔ False) ∧ (MMLnonT.nType = MMLnonT.nElogicOR ↔ False) ∧
      (MMLnonT.nType = MMLnonT.nElogicAND ↔ False) ∧ (MMLnonT.nType = MMLnonT.nEliteral ↔ False) ∧
      (MMLnonT.nType = MMLnonT.nElistop ↔ False) ∧ (MMLnonT.nType = MMLnonT.nElist2 ↔ False) ∧
      (MMLnonT.nType = MMLnonT.nElist1 ↔ False) ∧ (MMLnonT.nType = MMLnonT.nEhandle ↔ False) ∧
      (MMLnonT.nType = MMLnonT.nEcomp ↔ False) ∧ (MMLnonT.nType = MMLnonT.nEbefore ↔ False) ∧
      (MMLnonT.nType = MMLnonT.nEbase ↔ False) ∧ (MMLnonT.nType = MMLnonT.nEapp ↔ False) ∧
      (MMLnonT.nType = MMLnonT.nEadd ↔ False) ∧ (MMLnonT.nType = MMLnonT.nE ↔ False) ∧
      (MMLnonT.nType = MMLnonT.nDtypeDecls ↔ False) ∧ (MMLnonT.nType = MMLnonT.nDtypeDecl ↔ False) ∧
      (MMLnonT.nType = MMLnonT.nDtypeCons ↔ False) ∧ (MMLnonT.nType = MMLnonT.nDecls ↔ False) ∧
      (MMLnonT.nType = MMLnonT.nDecl ↔ False) ∧ (MMLnonT.nType = MMLnonT.nDconstructor ↔ False) ∧
      (MMLnonT.nType = MMLnonT.nDType ↔ False) ∧ (MMLnonT.nType = MMLnonT.nConstructorName ↔ False) ∧
      (MMLnonT.nType = MMLnonT.nCompOps ↔ False) ∧ (MMLnonT.nType = MMLnonT.nAndFDecls ↔ False) ∧
      (MMLnonT.nType = MMLnonT.nAddOps ↔ False) ∧ (MMLnonT.nTyVarList = MMLnonT.nType ↔ False) ∧
      (MMLnonT.nTyOp = MMLnonT.nType ↔ False) ∧ (MMLnonT.nTopLevelDecs = MMLnonT.nType ↔ False) ∧
      (MMLnonT.nTbaseList = MMLnonT.nType ↔ False) ∧ (MMLnonT.nTbase = MMLnonT.nType ↔ False) ∧
      (MMLnonT.nStructure = MMLnonT.nType ↔ False) ∧ (MMLnonT.nStructName = MMLnonT.nType ↔ False) ∧
      (MMLnonT.nSpecLineList = MMLnonT.nType ↔ False) ∧ (MMLnonT.nSpecLine = MMLnonT.nType ↔ False) ∧
      (MMLnonT.nSignatureValue = MMLnonT.nType ↔ False) ∧ (MMLnonT.nRelOps = MMLnonT.nType ↔ False) ∧
      (MMLnonT.nPtuple = MMLnonT.nType ↔ False) ∧ (MMLnonT.nPcons = MMLnonT.nType ↔ False) ∧
      (MMLnonT.nPbaseList1 = MMLnonT.nType ↔ False) ∧ (MMLnonT.nPbase = MMLnonT.nType ↔ False) ∧
      (MMLnonT.nPatternList = MMLnonT.nType ↔ False) ∧ (MMLnonT.nPattern = MMLnonT.nType ↔ False) ∧
      (MMLnonT.nPas = MMLnonT.nType ↔ False) ∧ (MMLnonT.nPapp = MMLnonT.nType ↔ False) ∧
      (MMLnonT.nPType = MMLnonT.nType ↔ False) ∧ (MMLnonT.nPTbase = MMLnonT.nType ↔ False) ∧
      (MMLnonT.nPEsfx = MMLnonT.nType ↔ False) ∧ (MMLnonT.nPEs = MMLnonT.nType ↔ False) ∧
      (MMLnonT.nPE = MMLnonT.nType ↔ False) ∧ (MMLnonT.nPConApp = MMLnonT.nType ↔ False) ∧
      tail27
    let tail25 : Prop :=
      (MMLnonT.nDtypeDecl = MMLnonT.nTypeAbbrevDec ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nTypeAbbrevDec ↔ False) ∧
      (MMLnonT.nDecls = MMLnonT.nTypeAbbrevDec ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nTypeAbbrevDec ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nTypeAbbrevDec ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nTypeAbbrevDec ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nTypeAbbrevDec ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nTypeAbbrevDec ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nTypeAbbrevDec ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nTypeAbbrevDec ↔ False) ∧
      (MMLnonT.nType = MMLnonT.nTyVarList ↔ False) ∧ (MMLnonT.nType = MMLnonT.nTyOp ↔ False) ∧
      (MMLnonT.nType = MMLnonT.nTopLevelDecs ↔ False) ∧ (MMLnonT.nType = MMLnonT.nTbaseList ↔ False) ∧
      (MMLnonT.nType = MMLnonT.nTbase ↔ False) ∧ (MMLnonT.nType = MMLnonT.nStructure ↔ False) ∧
      (MMLnonT.nType = MMLnonT.nStructName ↔ False) ∧ (MMLnonT.nType = MMLnonT.nSpecLineList ↔ False) ∧
      (MMLnonT.nType = MMLnonT.nSpecLine ↔ False) ∧ (MMLnonT.nType = MMLnonT.nSignatureValue ↔ False) ∧
      (MMLnonT.nType = MMLnonT.nRelOps ↔ False) ∧ (MMLnonT.nType = MMLnonT.nPtuple ↔ False) ∧
      (MMLnonT.nType = MMLnonT.nPcons ↔ False) ∧ (MMLnonT.nType = MMLnonT.nPbaseList1 ↔ False) ∧
      (MMLnonT.nType = MMLnonT.nPbase ↔ False) ∧ (MMLnonT.nType = MMLnonT.nPatternList ↔ False) ∧
      (MMLnonT.nType = MMLnonT.nPattern ↔ False) ∧ (MMLnonT.nType = MMLnonT.nPas ↔ False) ∧
      (MMLnonT.nType = MMLnonT.nPapp ↔ False) ∧ (MMLnonT.nType = MMLnonT.nPType ↔ False) ∧
      (MMLnonT.nType = MMLnonT.nPTbase ↔ False) ∧ (MMLnonT.nType = MMLnonT.nPEsfx ↔ False) ∧
      (MMLnonT.nType = MMLnonT.nPEs ↔ False) ∧ (MMLnonT.nType = MMLnonT.nPE ↔ False) ∧
      (MMLnonT.nType = MMLnonT.nPConApp ↔ False) ∧ (MMLnonT.nType = MMLnonT.nOptionalSignatureAscription ↔ False) ∧
      (MMLnonT.nType = MMLnonT.nOptTypEqn ↔ False) ∧ (MMLnonT.nType = MMLnonT.nOpID ↔ False) ∧
      (MMLnonT.nType = MMLnonT.nNonETopLevelDecs ↔ False) ∧ (MMLnonT.nType = MMLnonT.nMultOps ↔ False) ∧
      (MMLnonT.nType = MMLnonT.nModPath ↔ False) ∧ (MMLnonT.nType = MMLnonT.nListOps ↔ False) ∧
      (MMLnonT.nType = MMLnonT.nLetDecs ↔ False) ∧ (MMLnonT.nType = MMLnonT.nLetDec ↔ False) ∧
      (MMLnonT.nType = MMLnonT.nFQV ↔ False) ∧ (MMLnonT.nType = MMLnonT.nFDecl ↔ False) ∧
      (MMLnonT.nType = MMLnonT.nEtyped ↔ False) ∧ (MMLnonT.nType = MMLnonT.nEtuple ↔ False) ∧
      (MMLnonT.nType = MMLnonT.nEseq ↔ False) ∧ (MMLnonT.nType = MMLnonT.nErel ↔ False) ∧
      tail26
    let tail24 : Prop :=
      (MMLnonT.nStructure = MMLnonT.nTypeAbbrevDec ↔ False) ∧ (MMLnonT.nStructName = MMLnonT.nTypeAbbrevDec ↔ False) ∧
      (MMLnonT.nSpecLineList = MMLnonT.nTypeAbbrevDec ↔ False) ∧ (MMLnonT.nSpecLine = MMLnonT.nTypeAbbrevDec ↔ False) ∧
      (MMLnonT.nSignatureValue = MMLnonT.nTypeAbbrevDec ↔ False) ∧ (MMLnonT.nRelOps = MMLnonT.nTypeAbbrevDec ↔ False) ∧
      (MMLnonT.nPtuple = MMLnonT.nTypeAbbrevDec ↔ False) ∧ (MMLnonT.nPcons = MMLnonT.nTypeAbbrevDec ↔ False) ∧
      (MMLnonT.nPbaseList1 = MMLnonT.nTypeAbbrevDec ↔ False) ∧ (MMLnonT.nPbase = MMLnonT.nTypeAbbrevDec ↔ False) ∧
      (MMLnonT.nPatternList = MMLnonT.nTypeAbbrevDec ↔ False) ∧ (MMLnonT.nPattern = MMLnonT.nTypeAbbrevDec ↔ False) ∧
      (MMLnonT.nPas = MMLnonT.nTypeAbbrevDec ↔ False) ∧ (MMLnonT.nPapp = MMLnonT.nTypeAbbrevDec ↔ False) ∧
      (MMLnonT.nPType = MMLnonT.nTypeAbbrevDec ↔ False) ∧ (MMLnonT.nPTbase = MMLnonT.nTypeAbbrevDec ↔ False) ∧
      (MMLnonT.nPEsfx = MMLnonT.nTypeAbbrevDec ↔ False) ∧ (MMLnonT.nPEs = MMLnonT.nTypeAbbrevDec ↔ False) ∧
      (MMLnonT.nPE = MMLnonT.nTypeAbbrevDec ↔ False) ∧ (MMLnonT.nPConApp = MMLnonT.nTypeAbbrevDec ↔ False) ∧
      (MMLnonT.nOptionalSignatureAscription = MMLnonT.nTypeAbbrevDec ↔ False) ∧ (MMLnonT.nOptTypEqn = MMLnonT.nTypeAbbrevDec ↔ False) ∧
      (MMLnonT.nOpID = MMLnonT.nTypeAbbrevDec ↔ False) ∧ (MMLnonT.nNonETopLevelDecs = MMLnonT.nTypeAbbrevDec ↔ False) ∧
      (MMLnonT.nMultOps = MMLnonT.nTypeAbbrevDec ↔ False) ∧ (MMLnonT.nModPath = MMLnonT.nTypeAbbrevDec ↔ False) ∧
      (MMLnonT.nListOps = MMLnonT.nTypeAbbrevDec ↔ False) ∧ (MMLnonT.nLetDecs = MMLnonT.nTypeAbbrevDec ↔ False) ∧
      (MMLnonT.nLetDec = MMLnonT.nTypeAbbrevDec ↔ False) ∧ (MMLnonT.nFQV = MMLnonT.nTypeAbbrevDec ↔ False) ∧
      (MMLnonT.nFDecl = MMLnonT.nTypeAbbrevDec ↔ False) ∧ (MMLnonT.nEtyped = MMLnonT.nTypeAbbrevDec ↔ False) ∧
      (MMLnonT.nEtuple = MMLnonT.nTypeAbbrevDec ↔ False) ∧ (MMLnonT.nEseq = MMLnonT.nTypeAbbrevDec ↔ False) ∧
      (MMLnonT.nErel = MMLnonT.nTypeAbbrevDec ↔ False) ∧ (MMLnonT.nEmult = MMLnonT.nTypeAbbrevDec ↔ False) ∧
      (MMLnonT.nElogicOR = MMLnonT.nTypeAbbrevDec ↔ False) ∧ (MMLnonT.nElogicAND = MMLnonT.nTypeAbbrevDec ↔ False) ∧
      (MMLnonT.nEliteral = MMLnonT.nTypeAbbrevDec ↔ False) ∧ (MMLnonT.nElistop = MMLnonT.nTypeAbbrevDec ↔ False) ∧
      (MMLnonT.nElist2 = MMLnonT.nTypeAbbrevDec ↔ False) ∧ (MMLnonT.nElist1 = MMLnonT.nTypeAbbrevDec ↔ False) ∧
      (MMLnonT.nEhandle = MMLnonT.nTypeAbbrevDec ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nTypeAbbrevDec ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nTypeAbbrevDec ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nTypeAbbrevDec ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nTypeAbbrevDec ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nTypeAbbrevDec ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nTypeAbbrevDec ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nTypeAbbrevDec ↔ False) ∧
      tail25
    let tail23 : Prop :=
      (MMLnonT.nTypeAbbrevDec = MMLnonT.nPEsfx ↔ False) ∧ (MMLnonT.nTypeAbbrevDec = MMLnonT.nPEs ↔ False) ∧
      (MMLnonT.nTypeAbbrevDec = MMLnonT.nPE ↔ False) ∧ (MMLnonT.nTypeAbbrevDec = MMLnonT.nPConApp ↔ False) ∧
      (MMLnonT.nTypeAbbrevDec = MMLnonT.nOptionalSignatureAscription ↔ False) ∧ (MMLnonT.nTypeAbbrevDec = MMLnonT.nOptTypEqn ↔ False) ∧
      (MMLnonT.nTypeAbbrevDec = MMLnonT.nOpID ↔ False) ∧ (MMLnonT.nTypeAbbrevDec = MMLnonT.nNonETopLevelDecs ↔ False) ∧
      (MMLnonT.nTypeAbbrevDec = MMLnonT.nMultOps ↔ False) ∧ (MMLnonT.nTypeAbbrevDec = MMLnonT.nModPath ↔ False) ∧
      (MMLnonT.nTypeAbbrevDec = MMLnonT.nListOps ↔ False) ∧ (MMLnonT.nTypeAbbrevDec = MMLnonT.nLetDecs ↔ False) ∧
      (MMLnonT.nTypeAbbrevDec = MMLnonT.nLetDec ↔ False) ∧ (MMLnonT.nTypeAbbrevDec = MMLnonT.nFQV ↔ False) ∧
      (MMLnonT.nTypeAbbrevDec = MMLnonT.nFDecl ↔ False) ∧ (MMLnonT.nTypeAbbrevDec = MMLnonT.nEtyped ↔ False) ∧
      (MMLnonT.nTypeAbbrevDec = MMLnonT.nEtuple ↔ False) ∧ (MMLnonT.nTypeAbbrevDec = MMLnonT.nEseq ↔ False) ∧
      (MMLnonT.nTypeAbbrevDec = MMLnonT.nErel ↔ False) ∧ (MMLnonT.nTypeAbbrevDec = MMLnonT.nEmult ↔ False) ∧
      (MMLnonT.nTypeAbbrevDec = MMLnonT.nElogicOR ↔ False) ∧ (MMLnonT.nTypeAbbrevDec = MMLnonT.nElogicAND ↔ False) ∧
      (MMLnonT.nTypeAbbrevDec = MMLnonT.nEliteral ↔ False) ∧ (MMLnonT.nTypeAbbrevDec = MMLnonT.nElistop ↔ False) ∧
      (MMLnonT.nTypeAbbrevDec = MMLnonT.nElist2 ↔ False) ∧ (MMLnonT.nTypeAbbrevDec = MMLnonT.nElist1 ↔ False) ∧
      (MMLnonT.nTypeAbbrevDec = MMLnonT.nEhandle ↔ False) ∧ (MMLnonT.nTypeAbbrevDec = MMLnonT.nEcomp ↔ False) ∧
      (MMLnonT.nTypeAbbrevDec = MMLnonT.nEbefore ↔ False) ∧ (MMLnonT.nTypeAbbrevDec = MMLnonT.nEbase ↔ False) ∧
      (MMLnonT.nTypeAbbrevDec = MMLnonT.nEapp ↔ False) ∧ (MMLnonT.nTypeAbbrevDec = MMLnonT.nEadd ↔ False) ∧
      (MMLnonT.nTypeAbbrevDec = MMLnonT.nE ↔ False) ∧ (MMLnonT.nTypeAbbrevDec = MMLnonT.nDtypeDecls ↔ False) ∧
      (MMLnonT.nTypeAbbrevDec = MMLnonT.nDtypeDecl ↔ False) ∧ (MMLnonT.nTypeAbbrevDec = MMLnonT.nDtypeCons ↔ False) ∧
      (MMLnonT.nTypeAbbrevDec = MMLnonT.nDecls ↔ False) ∧ (MMLnonT.nTypeAbbrevDec = MMLnonT.nDecl ↔ False) ∧
      (MMLnonT.nTypeAbbrevDec = MMLnonT.nDconstructor ↔ False) ∧ (MMLnonT.nTypeAbbrevDec = MMLnonT.nDType ↔ False) ∧
      (MMLnonT.nTypeAbbrevDec = MMLnonT.nConstructorName ↔ False) ∧ (MMLnonT.nTypeAbbrevDec = MMLnonT.nCompOps ↔ False) ∧
      (MMLnonT.nTypeAbbrevDec = MMLnonT.nAndFDecls ↔ False) ∧ (MMLnonT.nTypeAbbrevDec = MMLnonT.nAddOps ↔ False) ∧
      (MMLnonT.nType = MMLnonT.nTypeAbbrevDec ↔ False) ∧ (MMLnonT.nTyVarList = MMLnonT.nTypeAbbrevDec ↔ False) ∧
      (MMLnonT.nTyOp = MMLnonT.nTypeAbbrevDec ↔ False) ∧ (MMLnonT.nTopLevelDecs = MMLnonT.nTypeAbbrevDec ↔ False) ∧
      (MMLnonT.nTbaseList = MMLnonT.nTypeAbbrevDec ↔ False) ∧ (MMLnonT.nTbase = MMLnonT.nTypeAbbrevDec ↔ False) ∧
      tail24
    let tail22 : Prop :=
      (MMLnonT.nEtuple = MMLnonT.nTypeDec ↔ False) ∧ (MMLnonT.nEseq = MMLnonT.nTypeDec ↔ False) ∧
      (MMLnonT.nErel = MMLnonT.nTypeDec ↔ False) ∧ (MMLnonT.nEmult = MMLnonT.nTypeDec ↔ False) ∧
      (MMLnonT.nElogicOR = MMLnonT.nTypeDec ↔ False) ∧ (MMLnonT.nElogicAND = MMLnonT.nTypeDec ↔ False) ∧
      (MMLnonT.nEliteral = MMLnonT.nTypeDec ↔ False) ∧ (MMLnonT.nElistop = MMLnonT.nTypeDec ↔ False) ∧
      (MMLnonT.nElist2 = MMLnonT.nTypeDec ↔ False) ∧ (MMLnonT.nElist1 = MMLnonT.nTypeDec ↔ False) ∧
      (MMLnonT.nEhandle = MMLnonT.nTypeDec ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nTypeDec ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nTypeDec ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nTypeDec ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nTypeDec ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nTypeDec ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nTypeDec ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nTypeDec ↔ False) ∧
      (MMLnonT.nDtypeDecl = MMLnonT.nTypeDec ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nTypeDec ↔ False) ∧
      (MMLnonT.nDecls = MMLnonT.nTypeDec ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nTypeDec ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nTypeDec ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nTypeDec ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nTypeDec ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nTypeDec ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nTypeDec ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nTypeDec ↔ False) ∧
      (MMLnonT.nTypeAbbrevDec = MMLnonT.nType ↔ False) ∧ (MMLnonT.nTypeAbbrevDec = MMLnonT.nTyVarList ↔ False) ∧
      (MMLnonT.nTypeAbbrevDec = MMLnonT.nTyOp ↔ False) ∧ (MMLnonT.nTypeAbbrevDec = MMLnonT.nTopLevelDecs ↔ False) ∧
      (MMLnonT.nTypeAbbrevDec = MMLnonT.nTbaseList ↔ False) ∧ (MMLnonT.nTypeAbbrevDec = MMLnonT.nTbase ↔ False) ∧
      (MMLnonT.nTypeAbbrevDec = MMLnonT.nStructure ↔ False) ∧ (MMLnonT.nTypeAbbrevDec = MMLnonT.nStructName ↔ False) ∧
      (MMLnonT.nTypeAbbrevDec = MMLnonT.nSpecLineList ↔ False) ∧ (MMLnonT.nTypeAbbrevDec = MMLnonT.nSpecLine ↔ False) ∧
      (MMLnonT.nTypeAbbrevDec = MMLnonT.nSignatureValue ↔ False) ∧ (MMLnonT.nTypeAbbrevDec = MMLnonT.nRelOps ↔ False) ∧
      (MMLnonT.nTypeAbbrevDec = MMLnonT.nPtuple ↔ False) ∧ (MMLnonT.nTypeAbbrevDec = MMLnonT.nPcons ↔ False) ∧
      (MMLnonT.nTypeAbbrevDec = MMLnonT.nPbaseList1 ↔ False) ∧ (MMLnonT.nTypeAbbrevDec = MMLnonT.nPbase ↔ False) ∧
      (MMLnonT.nTypeAbbrevDec = MMLnonT.nPatternList ↔ False) ∧ (MMLnonT.nTypeAbbrevDec = MMLnonT.nPattern ↔ False) ∧
      (MMLnonT.nTypeAbbrevDec = MMLnonT.nPas ↔ False) ∧ (MMLnonT.nTypeAbbrevDec = MMLnonT.nPapp ↔ False) ∧
      (MMLnonT.nTypeAbbrevDec = MMLnonT.nPType ↔ False) ∧ (MMLnonT.nTypeAbbrevDec = MMLnonT.nPTbase ↔ False) ∧
      tail23
    let tail21 : Prop :=
      (MMLnonT.nTypeDec = MMLnonT.nDtypeDecls ↔ False) ∧ (MMLnonT.nTypeDec = MMLnonT.nDtypeDecl ↔ False) ∧
      (MMLnonT.nTypeDec = MMLnonT.nDtypeCons ↔ False) ∧ (MMLnonT.nTypeDec = MMLnonT.nDecls ↔ False) ∧
      (MMLnonT.nTypeDec = MMLnonT.nDecl ↔ False) ∧ (MMLnonT.nTypeDec = MMLnonT.nDconstructor ↔ False) ∧
      (MMLnonT.nTypeDec = MMLnonT.nDType ↔ False) ∧ (MMLnonT.nTypeDec = MMLnonT.nConstructorName ↔ False) ∧
      (MMLnonT.nTypeDec = MMLnonT.nCompOps ↔ False) ∧ (MMLnonT.nTypeDec = MMLnonT.nAndFDecls ↔ False) ∧
      (MMLnonT.nTypeDec = MMLnonT.nAddOps ↔ False) ∧ (MMLnonT.nTypeAbbrevDec = MMLnonT.nTypeDec ↔ False) ∧
      (MMLnonT.nType = MMLnonT.nTypeDec ↔ False) ∧ (MMLnonT.nTyVarList = MMLnonT.nTypeDec ↔ False) ∧
      (MMLnonT.nTyOp = MMLnonT.nTypeDec ↔ False) ∧ (MMLnonT.nTopLevelDecs = MMLnonT.nTypeDec ↔ False) ∧
      (MMLnonT.nTbaseList = MMLnonT.nTypeDec ↔ False) ∧ (MMLnonT.nTbase = MMLnonT.nTypeDec ↔ False) ∧
      (MMLnonT.nStructure = MMLnonT.nTypeDec ↔ False) ∧ (MMLnonT.nStructName = MMLnonT.nTypeDec ↔ False) ∧
      (MMLnonT.nSpecLineList = MMLnonT.nTypeDec ↔ False) ∧ (MMLnonT.nSpecLine = MMLnonT.nTypeDec ↔ False) ∧
      (MMLnonT.nSignatureValue = MMLnonT.nTypeDec ↔ False) ∧ (MMLnonT.nRelOps = MMLnonT.nTypeDec ↔ False) ∧
      (MMLnonT.nPtuple = MMLnonT.nTypeDec ↔ False) ∧ (MMLnonT.nPcons = MMLnonT.nTypeDec ↔ False) ∧
      (MMLnonT.nPbaseList1 = MMLnonT.nTypeDec ↔ False) ∧ (MMLnonT.nPbase = MMLnonT.nTypeDec ↔ False) ∧
      (MMLnonT.nPatternList = MMLnonT.nTypeDec ↔ False) ∧ (MMLnonT.nPattern = MMLnonT.nTypeDec ↔ False) ∧
      (MMLnonT.nPas = MMLnonT.nTypeDec ↔ False) ∧ (MMLnonT.nPapp = MMLnonT.nTypeDec ↔ False) ∧
      (MMLnonT.nPType = MMLnonT.nTypeDec ↔ False) ∧ (MMLnonT.nPTbase = MMLnonT.nTypeDec ↔ False) ∧
      (MMLnonT.nPEsfx = MMLnonT.nTypeDec ↔ False) ∧ (MMLnonT.nPEs = MMLnonT.nTypeDec ↔ False) ∧
      (MMLnonT.nPE = MMLnonT.nTypeDec ↔ False) ∧ (MMLnonT.nPConApp = MMLnonT.nTypeDec ↔ False) ∧
      (MMLnonT.nOptionalSignatureAscription = MMLnonT.nTypeDec ↔ False) ∧ (MMLnonT.nOptTypEqn = MMLnonT.nTypeDec ↔ False) ∧
      (MMLnonT.nOpID = MMLnonT.nTypeDec ↔ False) ∧ (MMLnonT.nNonETopLevelDecs = MMLnonT.nTypeDec ↔ False) ∧
      (MMLnonT.nMultOps = MMLnonT.nTypeDec ↔ False) ∧ (MMLnonT.nModPath = MMLnonT.nTypeDec ↔ False) ∧
      (MMLnonT.nListOps = MMLnonT.nTypeDec ↔ False) ∧ (MMLnonT.nLetDecs = MMLnonT.nTypeDec ↔ False) ∧
      (MMLnonT.nLetDec = MMLnonT.nTypeDec ↔ False) ∧ (MMLnonT.nFQV = MMLnonT.nTypeDec ↔ False) ∧
      (MMLnonT.nFDecl = MMLnonT.nTypeDec ↔ False) ∧ (MMLnonT.nEtyped = MMLnonT.nTypeDec ↔ False) ∧
      tail22
    let tail20 : Prop :=
      (MMLnonT.nTypeDec = MMLnonT.nTbase ↔ False) ∧ (MMLnonT.nTypeDec = MMLnonT.nStructure ↔ False) ∧
      (MMLnonT.nTypeDec = MMLnonT.nStructName ↔ False) ∧ (MMLnonT.nTypeDec = MMLnonT.nSpecLineList ↔ False) ∧
      (MMLnonT.nTypeDec = MMLnonT.nSpecLine ↔ False) ∧ (MMLnonT.nTypeDec = MMLnonT.nSignatureValue ↔ False) ∧
      (MMLnonT.nTypeDec = MMLnonT.nRelOps ↔ False) ∧ (MMLnonT.nTypeDec = MMLnonT.nPtuple ↔ False) ∧
      (MMLnonT.nTypeDec = MMLnonT.nPcons ↔ False) ∧ (MMLnonT.nTypeDec = MMLnonT.nPbaseList1 ↔ False) ∧
      (MMLnonT.nTypeDec = MMLnonT.nPbase ↔ False) ∧ (MMLnonT.nTypeDec = MMLnonT.nPatternList ↔ False) ∧
      (MMLnonT.nTypeDec = MMLnonT.nPattern ↔ False) ∧ (MMLnonT.nTypeDec = MMLnonT.nPas ↔ False) ∧
      (MMLnonT.nTypeDec = MMLnonT.nPapp ↔ False) ∧ (MMLnonT.nTypeDec = MMLnonT.nPType ↔ False) ∧
      (MMLnonT.nTypeDec = MMLnonT.nPTbase ↔ False) ∧ (MMLnonT.nTypeDec = MMLnonT.nPEsfx ↔ False) ∧
      (MMLnonT.nTypeDec = MMLnonT.nPEs ↔ False) ∧ (MMLnonT.nTypeDec = MMLnonT.nPE ↔ False) ∧
      (MMLnonT.nTypeDec = MMLnonT.nPConApp ↔ False) ∧ (MMLnonT.nTypeDec = MMLnonT.nOptionalSignatureAscription ↔ False) ∧
      (MMLnonT.nTypeDec = MMLnonT.nOptTypEqn ↔ False) ∧ (MMLnonT.nTypeDec = MMLnonT.nOpID ↔ False) ∧
      (MMLnonT.nTypeDec = MMLnonT.nNonETopLevelDecs ↔ False) ∧ (MMLnonT.nTypeDec = MMLnonT.nMultOps ↔ False) ∧
      (MMLnonT.nTypeDec = MMLnonT.nModPath ↔ False) ∧ (MMLnonT.nTypeDec = MMLnonT.nListOps ↔ False) ∧
      (MMLnonT.nTypeDec = MMLnonT.nLetDecs ↔ False) ∧ (MMLnonT.nTypeDec = MMLnonT.nLetDec ↔ False) ∧
      (MMLnonT.nTypeDec = MMLnonT.nFQV ↔ False) ∧ (MMLnonT.nTypeDec = MMLnonT.nFDecl ↔ False) ∧
      (MMLnonT.nTypeDec = MMLnonT.nEtyped ↔ False) ∧ (MMLnonT.nTypeDec = MMLnonT.nEtuple ↔ False) ∧
      (MMLnonT.nTypeDec = MMLnonT.nEseq ↔ False) ∧ (MMLnonT.nTypeDec = MMLnonT.nErel ↔ False) ∧
      (MMLnonT.nTypeDec = MMLnonT.nEmult ↔ False) ∧ (MMLnonT.nTypeDec = MMLnonT.nElogicOR ↔ False) ∧
      (MMLnonT.nTypeDec = MMLnonT.nElogicAND ↔ False) ∧ (MMLnonT.nTypeDec = MMLnonT.nEliteral ↔ False) ∧
      (MMLnonT.nTypeDec = MMLnonT.nElistop ↔ False) ∧ (MMLnonT.nTypeDec = MMLnonT.nElist2 ↔ False) ∧
      (MMLnonT.nTypeDec = MMLnonT.nElist1 ↔ False) ∧ (MMLnonT.nTypeDec = MMLnonT.nEhandle ↔ False) ∧
      (MMLnonT.nTypeDec = MMLnonT.nEcomp ↔ False) ∧ (MMLnonT.nTypeDec = MMLnonT.nEbefore ↔ False) ∧
      (MMLnonT.nTypeDec = MMLnonT.nEbase ↔ False) ∧ (MMLnonT.nTypeDec = MMLnonT.nEapp ↔ False) ∧
      (MMLnonT.nTypeDec = MMLnonT.nEadd ↔ False) ∧ (MMLnonT.nTypeDec = MMLnonT.nE ↔ False) ∧
      tail21
    let tail19 : Prop :=
      (MMLnonT.nPEsfx = MMLnonT.nTypeList1 ↔ False) ∧ (MMLnonT.nPEs = MMLnonT.nTypeList1 ↔ False) ∧
      (MMLnonT.nPE = MMLnonT.nTypeList1 ↔ False) ∧ (MMLnonT.nPConApp = MMLnonT.nTypeList1 ↔ False) ∧
      (MMLnonT.nOptionalSignatureAscription = MMLnonT.nTypeList1 ↔ False) ∧ (MMLnonT.nOptTypEqn = MMLnonT.nTypeList1 ↔ False) ∧
      (MMLnonT.nOpID = MMLnonT.nTypeList1 ↔ False) ∧ (MMLnonT.nNonETopLevelDecs = MMLnonT.nTypeList1 ↔ False) ∧
      (MMLnonT.nMultOps = MMLnonT.nTypeList1 ↔ False) ∧ (MMLnonT.nModPath = MMLnonT.nTypeList1 ↔ False) ∧
      (MMLnonT.nListOps = MMLnonT.nTypeList1 ↔ False) ∧ (MMLnonT.nLetDecs = MMLnonT.nTypeList1 ↔ False) ∧
      (MMLnonT.nLetDec = MMLnonT.nTypeList1 ↔ False) ∧ (MMLnonT.nFQV = MMLnonT.nTypeList1 ↔ False) ∧
      (MMLnonT.nFDecl = MMLnonT.nTypeList1 ↔ False) ∧ (MMLnonT.nEtyped = MMLnonT.nTypeList1 ↔ False) ∧
      (MMLnonT.nEtuple = MMLnonT.nTypeList1 ↔ False) ∧ (MMLnonT.nEseq = MMLnonT.nTypeList1 ↔ False) ∧
      (MMLnonT.nErel = MMLnonT.nTypeList1 ↔ False) ∧ (MMLnonT.nEmult = MMLnonT.nTypeList1 ↔ False) ∧
      (MMLnonT.nElogicOR = MMLnonT.nTypeList1 ↔ False) ∧ (MMLnonT.nElogicAND = MMLnonT.nTypeList1 ↔ False) ∧
      (MMLnonT.nEliteral = MMLnonT.nTypeList1 ↔ False) ∧ (MMLnonT.nElistop = MMLnonT.nTypeList1 ↔ False) ∧
      (MMLnonT.nElist2 = MMLnonT.nTypeList1 ↔ False) ∧ (MMLnonT.nElist1 = MMLnonT.nTypeList1 ↔ False) ∧
      (MMLnonT.nEhandle = MMLnonT.nTypeList1 ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nTypeList1 ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nTypeList1 ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nTypeList1 ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nTypeList1 ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nTypeList1 ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nTypeList1 ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nTypeList1 ↔ False) ∧
      (MMLnonT.nDtypeDecl = MMLnonT.nTypeList1 ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nTypeList1 ↔ False) ∧
      (MMLnonT.nDecls = MMLnonT.nTypeList1 ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nTypeList1 ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nTypeList1 ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nTypeList1 ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nTypeList1 ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nTypeList1 ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nTypeList1 ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nTypeList1 ↔ False) ∧
      (MMLnonT.nTypeDec = MMLnonT.nTypeAbbrevDec ↔ False) ∧ (MMLnonT.nTypeDec = MMLnonT.nType ↔ False) ∧
      (MMLnonT.nTypeDec = MMLnonT.nTyVarList ↔ False) ∧ (MMLnonT.nTypeDec = MMLnonT.nTyOp ↔ False) ∧
      (MMLnonT.nTypeDec = MMLnonT.nTopLevelDecs ↔ False) ∧ (MMLnonT.nTypeDec = MMLnonT.nTbaseList ↔ False) ∧
      tail20
    let tail18 : Prop :=
      (MMLnonT.nTypeList1 = MMLnonT.nErel ↔ False) ∧ (MMLnonT.nTypeList1 = MMLnonT.nEmult ↔ False) ∧
      (MMLnonT.nTypeList1 = MMLnonT.nElogicOR ↔ False) ∧ (MMLnonT.nTypeList1 = MMLnonT.nElogicAND ↔ False) ∧
      (MMLnonT.nTypeList1 = MMLnonT.nEliteral ↔ False) ∧ (MMLnonT.nTypeList1 = MMLnonT.nElistop ↔ False) ∧
      (MMLnonT.nTypeList1 = MMLnonT.nElist2 ↔ False) ∧ (MMLnonT.nTypeList1 = MMLnonT.nElist1 ↔ False) ∧
      (MMLnonT.nTypeList1 = MMLnonT.nEhandle ↔ False) ∧ (MMLnonT.nTypeList1 = MMLnonT.nEcomp ↔ False) ∧
      (MMLnonT.nTypeList1 = MMLnonT.nEbefore ↔ False) ∧ (MMLnonT.nTypeList1 = MMLnonT.nEbase ↔ False) ∧
      (MMLnonT.nTypeList1 = MMLnonT.nEapp ↔ False) ∧ (MMLnonT.nTypeList1 = MMLnonT.nEadd ↔ False) ∧
      (MMLnonT.nTypeList1 = MMLnonT.nE ↔ False) ∧ (MMLnonT.nTypeList1 = MMLnonT.nDtypeDecls ↔ False) ∧
      (MMLnonT.nTypeList1 = MMLnonT.nDtypeDecl ↔ False) ∧ (MMLnonT.nTypeList1 = MMLnonT.nDtypeCons ↔ False) ∧
      (MMLnonT.nTypeList1 = MMLnonT.nDecls ↔ False) ∧ (MMLnonT.nTypeList1 = MMLnonT.nDecl ↔ False) ∧
      (MMLnonT.nTypeList1 = MMLnonT.nDconstructor ↔ False) ∧ (MMLnonT.nTypeList1 = MMLnonT.nDType ↔ False) ∧
      (MMLnonT.nTypeList1 = MMLnonT.nConstructorName ↔ False) ∧ (MMLnonT.nTypeList1 = MMLnonT.nCompOps ↔ False) ∧
      (MMLnonT.nTypeList1 = MMLnonT.nAndFDecls ↔ False) ∧ (MMLnonT.nTypeList1 = MMLnonT.nAddOps ↔ False) ∧
      (MMLnonT.nTypeDec = MMLnonT.nTypeList1 ↔ False) ∧ (MMLnonT.nTypeAbbrevDec = MMLnonT.nTypeList1 ↔ False) ∧
      (MMLnonT.nType = MMLnonT.nTypeList1 ↔ False) ∧ (MMLnonT.nTyVarList = MMLnonT.nTypeList1 ↔ False) ∧
      (MMLnonT.nTyOp = MMLnonT.nTypeList1 ↔ False) ∧ (MMLnonT.nTopLevelDecs = MMLnonT.nTypeList1 ↔ False) ∧
      (MMLnonT.nTbaseList = MMLnonT.nTypeList1 ↔ False) ∧ (MMLnonT.nTbase = MMLnonT.nTypeList1 ↔ False) ∧
      (MMLnonT.nStructure = MMLnonT.nTypeList1 ↔ False) ∧ (MMLnonT.nStructName = MMLnonT.nTypeList1 ↔ False) ∧
      (MMLnonT.nSpecLineList = MMLnonT.nTypeList1 ↔ False) ∧ (MMLnonT.nSpecLine = MMLnonT.nTypeList1 ↔ False) ∧
      (MMLnonT.nSignatureValue = MMLnonT.nTypeList1 ↔ False) ∧ (MMLnonT.nRelOps = MMLnonT.nTypeList1 ↔ False) ∧
      (MMLnonT.nPtuple = MMLnonT.nTypeList1 ↔ False) ∧ (MMLnonT.nPcons = MMLnonT.nTypeList1 ↔ False) ∧
      (MMLnonT.nPbaseList1 = MMLnonT.nTypeList1 ↔ False) ∧ (MMLnonT.nPbase = MMLnonT.nTypeList1 ↔ False) ∧
      (MMLnonT.nPatternList = MMLnonT.nTypeList1 ↔ False) ∧ (MMLnonT.nPattern = MMLnonT.nTypeList1 ↔ False) ∧
      (MMLnonT.nPas = MMLnonT.nTypeList1 ↔ False) ∧ (MMLnonT.nPapp = MMLnonT.nTypeList1 ↔ False) ∧
      (MMLnonT.nPType = MMLnonT.nTypeList1 ↔ False) ∧ (MMLnonT.nPTbase = MMLnonT.nTypeList1 ↔ False) ∧
      tail19
    let tail17 : Prop :=
      (MMLnonT.nDecls = MMLnonT.nTypeList2 ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nTypeList2 ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nTypeList2 ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nTypeList2 ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nTypeList2 ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nTypeList2 ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nTypeList2 ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nTypeList2 ↔ False) ∧
      (MMLnonT.nTypeList1 = MMLnonT.nTypeDec ↔ False) ∧ (MMLnonT.nTypeList1 = MMLnonT.nTypeAbbrevDec ↔ False) ∧
      (MMLnonT.nTypeList1 = MMLnonT.nType ↔ False) ∧ (MMLnonT.nTypeList1 = MMLnonT.nTyVarList ↔ False) ∧
      (MMLnonT.nTypeList1 = MMLnonT.nTyOp ↔ False) ∧ (MMLnonT.nTypeList1 = MMLnonT.nTopLevelDecs ↔ False) ∧
      (MMLnonT.nTypeList1 = MMLnonT.nTbaseList ↔ False) ∧ (MMLnonT.nTypeList1 = MMLnonT.nTbase ↔ False) ∧
      (MMLnonT.nTypeList1 = MMLnonT.nStructure ↔ False) ∧ (MMLnonT.nTypeList1 = MMLnonT.nStructName ↔ False) ∧
      (MMLnonT.nTypeList1 = MMLnonT.nSpecLineList ↔ False) ∧ (MMLnonT.nTypeList1 = MMLnonT.nSpecLine ↔ False) ∧
      (MMLnonT.nTypeList1 = MMLnonT.nSignatureValue ↔ False) ∧ (MMLnonT.nTypeList1 = MMLnonT.nRelOps ↔ False) ∧
      (MMLnonT.nTypeList1 = MMLnonT.nPtuple ↔ False) ∧ (MMLnonT.nTypeList1 = MMLnonT.nPcons ↔ False) ∧
      (MMLnonT.nTypeList1 = MMLnonT.nPbaseList1 ↔ False) ∧ (MMLnonT.nTypeList1 = MMLnonT.nPbase ↔ False) ∧
      (MMLnonT.nTypeList1 = MMLnonT.nPatternList ↔ False) ∧ (MMLnonT.nTypeList1 = MMLnonT.nPattern ↔ False) ∧
      (MMLnonT.nTypeList1 = MMLnonT.nPas ↔ False) ∧ (MMLnonT.nTypeList1 = MMLnonT.nPapp ↔ False) ∧
      (MMLnonT.nTypeList1 = MMLnonT.nPType ↔ False) ∧ (MMLnonT.nTypeList1 = MMLnonT.nPTbase ↔ False) ∧
      (MMLnonT.nTypeList1 = MMLnonT.nPEsfx ↔ False) ∧ (MMLnonT.nTypeList1 = MMLnonT.nPEs ↔ False) ∧
      (MMLnonT.nTypeList1 = MMLnonT.nPE ↔ False) ∧ (MMLnonT.nTypeList1 = MMLnonT.nPConApp ↔ False) ∧
      (MMLnonT.nTypeList1 = MMLnonT.nOptionalSignatureAscription ↔ False) ∧ (MMLnonT.nTypeList1 = MMLnonT.nOptTypEqn ↔ False) ∧
      (MMLnonT.nTypeList1 = MMLnonT.nOpID ↔ False) ∧ (MMLnonT.nTypeList1 = MMLnonT.nNonETopLevelDecs ↔ False) ∧
      (MMLnonT.nTypeList1 = MMLnonT.nMultOps ↔ False) ∧ (MMLnonT.nTypeList1 = MMLnonT.nModPath ↔ False) ∧
      (MMLnonT.nTypeList1 = MMLnonT.nListOps ↔ False) ∧ (MMLnonT.nTypeList1 = MMLnonT.nLetDecs ↔ False) ∧
      (MMLnonT.nTypeList1 = MMLnonT.nLetDec ↔ False) ∧ (MMLnonT.nTypeList1 = MMLnonT.nFQV ↔ False) ∧
      (MMLnonT.nTypeList1 = MMLnonT.nFDecl ↔ False) ∧ (MMLnonT.nTypeList1 = MMLnonT.nEtyped ↔ False) ∧
      (MMLnonT.nTypeList1 = MMLnonT.nEtuple ↔ False) ∧ (MMLnonT.nTypeList1 = MMLnonT.nEseq ↔ False) ∧
      tail18
    let tail16 : Prop :=
      (MMLnonT.nSpecLineList = MMLnonT.nTypeList2 ↔ False) ∧ (MMLnonT.nSpecLine = MMLnonT.nTypeList2 ↔ False) ∧
      (MMLnonT.nSignatureValue = MMLnonT.nTypeList2 ↔ False) ∧ (MMLnonT.nRelOps = MMLnonT.nTypeList2 ↔ False) ∧
      (MMLnonT.nPtuple = MMLnonT.nTypeList2 ↔ False) ∧ (MMLnonT.nPcons = MMLnonT.nTypeList2 ↔ False) ∧
      (MMLnonT.nPbaseList1 = MMLnonT.nTypeList2 ↔ False) ∧ (MMLnonT.nPbase = MMLnonT.nTypeList2 ↔ False) ∧
      (MMLnonT.nPatternList = MMLnonT.nTypeList2 ↔ False) ∧ (MMLnonT.nPattern = MMLnonT.nTypeList2 ↔ False) ∧
      (MMLnonT.nPas = MMLnonT.nTypeList2 ↔ False) ∧ (MMLnonT.nPapp = MMLnonT.nTypeList2 ↔ False) ∧
      (MMLnonT.nPType = MMLnonT.nTypeList2 ↔ False) ∧ (MMLnonT.nPTbase = MMLnonT.nTypeList2 ↔ False) ∧
      (MMLnonT.nPEsfx = MMLnonT.nTypeList2 ↔ False) ∧ (MMLnonT.nPEs = MMLnonT.nTypeList2 ↔ False) ∧
      (MMLnonT.nPE = MMLnonT.nTypeList2 ↔ False) ∧ (MMLnonT.nPConApp = MMLnonT.nTypeList2 ↔ False) ∧
      (MMLnonT.nOptionalSignatureAscription = MMLnonT.nTypeList2 ↔ False) ∧ (MMLnonT.nOptTypEqn = MMLnonT.nTypeList2 ↔ False) ∧
      (MMLnonT.nOpID = MMLnonT.nTypeList2 ↔ False) ∧ (MMLnonT.nNonETopLevelDecs = MMLnonT.nTypeList2 ↔ False) ∧
      (MMLnonT.nMultOps = MMLnonT.nTypeList2 ↔ False) ∧ (MMLnonT.nModPath = MMLnonT.nTypeList2 ↔ False) ∧
      (MMLnonT.nListOps = MMLnonT.nTypeList2 ↔ False) ∧ (MMLnonT.nLetDecs = MMLnonT.nTypeList2 ↔ False) ∧
      (MMLnonT.nLetDec = MMLnonT.nTypeList2 ↔ False) ∧ (MMLnonT.nFQV = MMLnonT.nTypeList2 ↔ False) ∧
      (MMLnonT.nFDecl = MMLnonT.nTypeList2 ↔ False) ∧ (MMLnonT.nEtyped = MMLnonT.nTypeList2 ↔ False) ∧
      (MMLnonT.nEtuple = MMLnonT.nTypeList2 ↔ False) ∧ (MMLnonT.nEseq = MMLnonT.nTypeList2 ↔ False) ∧
      (MMLnonT.nErel = MMLnonT.nTypeList2 ↔ False) ∧ (MMLnonT.nEmult = MMLnonT.nTypeList2 ↔ False) ∧
      (MMLnonT.nElogicOR = MMLnonT.nTypeList2 ↔ False) ∧ (MMLnonT.nElogicAND = MMLnonT.nTypeList2 ↔ False) ∧
      (MMLnonT.nEliteral = MMLnonT.nTypeList2 ↔ False) ∧ (MMLnonT.nElistop = MMLnonT.nTypeList2 ↔ False) ∧
      (MMLnonT.nElist2 = MMLnonT.nTypeList2 ↔ False) ∧ (MMLnonT.nElist1 = MMLnonT.nTypeList2 ↔ False) ∧
      (MMLnonT.nEhandle = MMLnonT.nTypeList2 ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nTypeList2 ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nTypeList2 ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nTypeList2 ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nTypeList2 ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nTypeList2 ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nTypeList2 ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nTypeList2 ↔ False) ∧
      (MMLnonT.nDtypeDecl = MMLnonT.nTypeList2 ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nTypeList2 ↔ False) ∧
      tail17
    let tail15 : Prop :=
      (MMLnonT.nTypeList2 = MMLnonT.nOptTypEqn ↔ False) ∧ (MMLnonT.nTypeList2 = MMLnonT.nOpID ↔ False) ∧
      (MMLnonT.nTypeList2 = MMLnonT.nNonETopLevelDecs ↔ False) ∧ (MMLnonT.nTypeList2 = MMLnonT.nMultOps ↔ False) ∧
      (MMLnonT.nTypeList2 = MMLnonT.nModPath ↔ False) ∧ (MMLnonT.nTypeList2 = MMLnonT.nListOps ↔ False) ∧
      (MMLnonT.nTypeList2 = MMLnonT.nLetDecs ↔ False) ∧ (MMLnonT.nTypeList2 = MMLnonT.nLetDec ↔ False) ∧
      (MMLnonT.nTypeList2 = MMLnonT.nFQV ↔ False) ∧ (MMLnonT.nTypeList2 = MMLnonT.nFDecl ↔ False) ∧
      (MMLnonT.nTypeList2 = MMLnonT.nEtyped ↔ False) ∧ (MMLnonT.nTypeList2 = MMLnonT.nEtuple ↔ False) ∧
      (MMLnonT.nTypeList2 = MMLnonT.nEseq ↔ False) ∧ (MMLnonT.nTypeList2 = MMLnonT.nErel ↔ False) ∧
      (MMLnonT.nTypeList2 = MMLnonT.nEmult ↔ False) ∧ (MMLnonT.nTypeList2 = MMLnonT.nElogicOR ↔ False) ∧
      (MMLnonT.nTypeList2 = MMLnonT.nElogicAND ↔ False) ∧ (MMLnonT.nTypeList2 = MMLnonT.nEliteral ↔ False) ∧
      (MMLnonT.nTypeList2 = MMLnonT.nElistop ↔ False) ∧ (MMLnonT.nTypeList2 = MMLnonT.nElist2 ↔ False) ∧
      (MMLnonT.nTypeList2 = MMLnonT.nElist1 ↔ False) ∧ (MMLnonT.nTypeList2 = MMLnonT.nEhandle ↔ False) ∧
      (MMLnonT.nTypeList2 = MMLnonT.nEcomp ↔ False) ∧ (MMLnonT.nTypeList2 = MMLnonT.nEbefore ↔ False) ∧
      (MMLnonT.nTypeList2 = MMLnonT.nEbase ↔ False) ∧ (MMLnonT.nTypeList2 = MMLnonT.nEapp ↔ False) ∧
      (MMLnonT.nTypeList2 = MMLnonT.nEadd ↔ False) ∧ (MMLnonT.nTypeList2 = MMLnonT.nE ↔ False) ∧
      (MMLnonT.nTypeList2 = MMLnonT.nDtypeDecls ↔ False) ∧ (MMLnonT.nTypeList2 = MMLnonT.nDtypeDecl ↔ False) ∧
      (MMLnonT.nTypeList2 = MMLnonT.nDtypeCons ↔ False) ∧ (MMLnonT.nTypeList2 = MMLnonT.nDecls ↔ False) ∧
      (MMLnonT.nTypeList2 = MMLnonT.nDecl ↔ False) ∧ (MMLnonT.nTypeList2 = MMLnonT.nDconstructor ↔ False) ∧
      (MMLnonT.nTypeList2 = MMLnonT.nDType ↔ False) ∧ (MMLnonT.nTypeList2 = MMLnonT.nConstructorName ↔ False) ∧
      (MMLnonT.nTypeList2 = MMLnonT.nCompOps ↔ False) ∧ (MMLnonT.nTypeList2 = MMLnonT.nAndFDecls ↔ False) ∧
      (MMLnonT.nTypeList2 = MMLnonT.nAddOps ↔ False) ∧ (MMLnonT.nTypeList1 = MMLnonT.nTypeList2 ↔ False) ∧
      (MMLnonT.nTypeDec = MMLnonT.nTypeList2 ↔ False) ∧ (MMLnonT.nTypeAbbrevDec = MMLnonT.nTypeList2 ↔ False) ∧
      (MMLnonT.nType = MMLnonT.nTypeList2 ↔ False) ∧ (MMLnonT.nTyVarList = MMLnonT.nTypeList2 ↔ False) ∧
      (MMLnonT.nTyOp = MMLnonT.nTypeList2 ↔ False) ∧ (MMLnonT.nTopLevelDecs = MMLnonT.nTypeList2 ↔ False) ∧
      (MMLnonT.nTbaseList = MMLnonT.nTypeList2 ↔ False) ∧ (MMLnonT.nTbase = MMLnonT.nTypeList2 ↔ False) ∧
      (MMLnonT.nStructure = MMLnonT.nTypeList2 ↔ False) ∧ (MMLnonT.nStructName = MMLnonT.nTypeList2 ↔ False) ∧
      tail16
    let tail14 : Prop :=
      (MMLnonT.nElist2 = MMLnonT.nTypeName ↔ False) ∧ (MMLnonT.nElist1 = MMLnonT.nTypeName ↔ False) ∧
      (MMLnonT.nEhandle = MMLnonT.nTypeName ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nTypeName ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nTypeName ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nTypeName ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nTypeName ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nTypeName ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nTypeName ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nTypeName ↔ False) ∧
      (MMLnonT.nDtypeDecl = MMLnonT.nTypeName ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nTypeName ↔ False) ∧
      (MMLnonT.nDecls = MMLnonT.nTypeName ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nTypeName ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nTypeName ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nTypeName ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nTypeName ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nTypeName ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nTypeName ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nTypeName ↔ False) ∧
      (MMLnonT.nTypeList2 = MMLnonT.nTypeList1 ↔ False) ∧ (MMLnonT.nTypeList2 = MMLnonT.nTypeDec ↔ False) ∧
      (MMLnonT.nTypeList2 = MMLnonT.nTypeAbbrevDec ↔ False) ∧ (MMLnonT.nTypeList2 = MMLnonT.nType ↔ False) ∧
      (MMLnonT.nTypeList2 = MMLnonT.nTyVarList ↔ False) ∧ (MMLnonT.nTypeList2 = MMLnonT.nTyOp ↔ False) ∧
      (MMLnonT.nTypeList2 = MMLnonT.nTopLevelDecs ↔ False) ∧ (MMLnonT.nTypeList2 = MMLnonT.nTbaseList ↔ False) ∧
      (MMLnonT.nTypeList2 = MMLnonT.nTbase ↔ False) ∧ (MMLnonT.nTypeList2 = MMLnonT.nStructure ↔ False) ∧
      (MMLnonT.nTypeList2 = MMLnonT.nStructName ↔ False) ∧ (MMLnonT.nTypeList2 = MMLnonT.nSpecLineList ↔ False) ∧
      (MMLnonT.nTypeList2 = MMLnonT.nSpecLine ↔ False) ∧ (MMLnonT.nTypeList2 = MMLnonT.nSignatureValue ↔ False) ∧
      (MMLnonT.nTypeList2 = MMLnonT.nRelOps ↔ False) ∧ (MMLnonT.nTypeList2 = MMLnonT.nPtuple ↔ False) ∧
      (MMLnonT.nTypeList2 = MMLnonT.nPcons ↔ False) ∧ (MMLnonT.nTypeList2 = MMLnonT.nPbaseList1 ↔ False) ∧
      (MMLnonT.nTypeList2 = MMLnonT.nPbase ↔ False) ∧ (MMLnonT.nTypeList2 = MMLnonT.nPatternList ↔ False) ∧
      (MMLnonT.nTypeList2 = MMLnonT.nPattern ↔ False) ∧ (MMLnonT.nTypeList2 = MMLnonT.nPas ↔ False) ∧
      (MMLnonT.nTypeList2 = MMLnonT.nPapp ↔ False) ∧ (MMLnonT.nTypeList2 = MMLnonT.nPType ↔ False) ∧
      (MMLnonT.nTypeList2 = MMLnonT.nPTbase ↔ False) ∧ (MMLnonT.nTypeList2 = MMLnonT.nPEsfx ↔ False) ∧
      (MMLnonT.nTypeList2 = MMLnonT.nPEs ↔ False) ∧ (MMLnonT.nTypeList2 = MMLnonT.nPE ↔ False) ∧
      (MMLnonT.nTypeList2 = MMLnonT.nPConApp ↔ False) ∧ (MMLnonT.nTypeList2 = MMLnonT.nOptionalSignatureAscription ↔ False) ∧
      tail15
    let tail13 : Prop :=
      (MMLnonT.nTypeList2 = MMLnonT.nTypeName ↔ False) ∧ (MMLnonT.nTypeList1 = MMLnonT.nTypeName ↔ False) ∧
      (MMLnonT.nTypeDec = MMLnonT.nTypeName ↔ False) ∧ (MMLnonT.nTypeAbbrevDec = MMLnonT.nTypeName ↔ False) ∧
      (MMLnonT.nType = MMLnonT.nTypeName ↔ False) ∧ (MMLnonT.nTyVarList = MMLnonT.nTypeName ↔ False) ∧
      (MMLnonT.nTyOp = MMLnonT.nTypeName ↔ False) ∧ (MMLnonT.nTopLevelDecs = MMLnonT.nTypeName ↔ False) ∧
      (MMLnonT.nTbaseList = MMLnonT.nTypeName ↔ False) ∧ (MMLnonT.nTbase = MMLnonT.nTypeName ↔ False) ∧
      (MMLnonT.nStructure = MMLnonT.nTypeName ↔ False) ∧ (MMLnonT.nStructName = MMLnonT.nTypeName ↔ False) ∧
      (MMLnonT.nSpecLineList = MMLnonT.nTypeName ↔ False) ∧ (MMLnonT.nSpecLine = MMLnonT.nTypeName ↔ False) ∧
      (MMLnonT.nSignatureValue = MMLnonT.nTypeName ↔ False) ∧ (MMLnonT.nRelOps = MMLnonT.nTypeName ↔ False) ∧
      (MMLnonT.nPtuple = MMLnonT.nTypeName ↔ False) ∧ (MMLnonT.nPcons = MMLnonT.nTypeName ↔ False) ∧
      (MMLnonT.nPbaseList1 = MMLnonT.nTypeName ↔ False) ∧ (MMLnonT.nPbase = MMLnonT.nTypeName ↔ False) ∧
      (MMLnonT.nPatternList = MMLnonT.nTypeName ↔ False) ∧ (MMLnonT.nPattern = MMLnonT.nTypeName ↔ False) ∧
      (MMLnonT.nPas = MMLnonT.nTypeName ↔ False) ∧ (MMLnonT.nPapp = MMLnonT.nTypeName ↔ False) ∧
      (MMLnonT.nPType = MMLnonT.nTypeName ↔ False) ∧ (MMLnonT.nPTbase = MMLnonT.nTypeName ↔ False) ∧
      (MMLnonT.nPEsfx = MMLnonT.nTypeName ↔ False) ∧ (MMLnonT.nPEs = MMLnonT.nTypeName ↔ False) ∧
      (MMLnonT.nPE = MMLnonT.nTypeName ↔ False) ∧ (MMLnonT.nPConApp = MMLnonT.nTypeName ↔ False) ∧
      (MMLnonT.nOptionalSignatureAscription = MMLnonT.nTypeName ↔ False) ∧ (MMLnonT.nOptTypEqn = MMLnonT.nTypeName ↔ False) ∧
      (MMLnonT.nOpID = MMLnonT.nTypeName ↔ False) ∧ (MMLnonT.nNonETopLevelDecs = MMLnonT.nTypeName ↔ False) ∧
      (MMLnonT.nMultOps = MMLnonT.nTypeName ↔ False) ∧ (MMLnonT.nModPath = MMLnonT.nTypeName ↔ False) ∧
      (MMLnonT.nListOps = MMLnonT.nTypeName ↔ False) ∧ (MMLnonT.nLetDecs = MMLnonT.nTypeName ↔ False) ∧
      (MMLnonT.nLetDec = MMLnonT.nTypeName ↔ False) ∧ (MMLnonT.nFQV = MMLnonT.nTypeName ↔ False) ∧
      (MMLnonT.nFDecl = MMLnonT.nTypeName ↔ False) ∧ (MMLnonT.nEtyped = MMLnonT.nTypeName ↔ False) ∧
      (MMLnonT.nEtuple = MMLnonT.nTypeName ↔ False) ∧ (MMLnonT.nEseq = MMLnonT.nTypeName ↔ False) ∧
      (MMLnonT.nErel = MMLnonT.nTypeName ↔ False) ∧ (MMLnonT.nEmult = MMLnonT.nTypeName ↔ False) ∧
      (MMLnonT.nElogicOR = MMLnonT.nTypeName ↔ False) ∧ (MMLnonT.nElogicAND = MMLnonT.nTypeName ↔ False) ∧
      (MMLnonT.nEliteral = MMLnonT.nTypeName ↔ False) ∧ (MMLnonT.nElistop = MMLnonT.nTypeName ↔ False) ∧
      tail14
    let tail12 : Prop :=
      (MMLnonT.nTypeName = MMLnonT.nPatternList ↔ False) ∧ (MMLnonT.nTypeName = MMLnonT.nPattern ↔ False) ∧
      (MMLnonT.nTypeName = MMLnonT.nPas ↔ False) ∧ (MMLnonT.nTypeName = MMLnonT.nPapp ↔ False) ∧
      (MMLnonT.nTypeName = MMLnonT.nPType ↔ False) ∧ (MMLnonT.nTypeName = MMLnonT.nPTbase ↔ False) ∧
      (MMLnonT.nTypeName = MMLnonT.nPEsfx ↔ False) ∧ (MMLnonT.nTypeName = MMLnonT.nPEs ↔ False) ∧
      (MMLnonT.nTypeName = MMLnonT.nPE ↔ False) ∧ (MMLnonT.nTypeName = MMLnonT.nPConApp ↔ False) ∧
      (MMLnonT.nTypeName = MMLnonT.nOptionalSignatureAscription ↔ False) ∧ (MMLnonT.nTypeName = MMLnonT.nOptTypEqn ↔ False) ∧
      (MMLnonT.nTypeName = MMLnonT.nOpID ↔ False) ∧ (MMLnonT.nTypeName = MMLnonT.nNonETopLevelDecs ↔ False) ∧
      (MMLnonT.nTypeName = MMLnonT.nMultOps ↔ False) ∧ (MMLnonT.nTypeName = MMLnonT.nModPath ↔ False) ∧
      (MMLnonT.nTypeName = MMLnonT.nListOps ↔ False) ∧ (MMLnonT.nTypeName = MMLnonT.nLetDecs ↔ False) ∧
      (MMLnonT.nTypeName = MMLnonT.nLetDec ↔ False) ∧ (MMLnonT.nTypeName = MMLnonT.nFQV ↔ False) ∧
      (MMLnonT.nTypeName = MMLnonT.nFDecl ↔ False) ∧ (MMLnonT.nTypeName = MMLnonT.nEtyped ↔ False) ∧
      (MMLnonT.nTypeName = MMLnonT.nEtuple ↔ False) ∧ (MMLnonT.nTypeName = MMLnonT.nEseq ↔ False) ∧
      (MMLnonT.nTypeName = MMLnonT.nErel ↔ False) ∧ (MMLnonT.nTypeName = MMLnonT.nEmult ↔ False) ∧
      (MMLnonT.nTypeName = MMLnonT.nElogicOR ↔ False) ∧ (MMLnonT.nTypeName = MMLnonT.nElogicAND ↔ False) ∧
      (MMLnonT.nTypeName = MMLnonT.nEliteral ↔ False) ∧ (MMLnonT.nTypeName = MMLnonT.nElistop ↔ False) ∧
      (MMLnonT.nTypeName = MMLnonT.nElist2 ↔ False) ∧ (MMLnonT.nTypeName = MMLnonT.nElist1 ↔ False) ∧
      (MMLnonT.nTypeName = MMLnonT.nEhandle ↔ False) ∧ (MMLnonT.nTypeName = MMLnonT.nEcomp ↔ False) ∧
      (MMLnonT.nTypeName = MMLnonT.nEbefore ↔ False) ∧ (MMLnonT.nTypeName = MMLnonT.nEbase ↔ False) ∧
      (MMLnonT.nTypeName = MMLnonT.nEapp ↔ False) ∧ (MMLnonT.nTypeName = MMLnonT.nEadd ↔ False) ∧
      (MMLnonT.nTypeName = MMLnonT.nE ↔ False) ∧ (MMLnonT.nTypeName = MMLnonT.nDtypeDecls ↔ False) ∧
      (MMLnonT.nTypeName = MMLnonT.nDtypeDecl ↔ False) ∧ (MMLnonT.nTypeName = MMLnonT.nDtypeCons ↔ False) ∧
      (MMLnonT.nTypeName = MMLnonT.nDecls ↔ False) ∧ (MMLnonT.nTypeName = MMLnonT.nDecl ↔ False) ∧
      (MMLnonT.nTypeName = MMLnonT.nDconstructor ↔ False) ∧ (MMLnonT.nTypeName = MMLnonT.nDType ↔ False) ∧
      (MMLnonT.nTypeName = MMLnonT.nConstructorName ↔ False) ∧ (MMLnonT.nTypeName = MMLnonT.nCompOps ↔ False) ∧
      (MMLnonT.nTypeName = MMLnonT.nAndFDecls ↔ False) ∧ (MMLnonT.nTypeName = MMLnonT.nAddOps ↔ False) ∧
      tail13
    let tail11 : Prop :=
      (MMLnonT.nFDecl = MMLnonT.nTyvarN ↔ False) ∧ (MMLnonT.nEtyped = MMLnonT.nTyvarN ↔ False) ∧
      (MMLnonT.nEtuple = MMLnonT.nTyvarN ↔ False) ∧ (MMLnonT.nEseq = MMLnonT.nTyvarN ↔ False) ∧
      (MMLnonT.nErel = MMLnonT.nTyvarN ↔ False) ∧ (MMLnonT.nEmult = MMLnonT.nTyvarN ↔ False) ∧
      (MMLnonT.nElogicOR = MMLnonT.nTyvarN ↔ False) ∧ (MMLnonT.nElogicAND = MMLnonT.nTyvarN ↔ False) ∧
      (MMLnonT.nEliteral = MMLnonT.nTyvarN ↔ False) ∧ (MMLnonT.nElistop = MMLnonT.nTyvarN ↔ False) ∧
      (MMLnonT.nElist2 = MMLnonT.nTyvarN ↔ False) ∧ (MMLnonT.nElist1 = MMLnonT.nTyvarN ↔ False) ∧
      (MMLnonT.nEhandle = MMLnonT.nTyvarN ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nTyvarN ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nTyvarN ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nTyvarN ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nTyvarN ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nTyvarN ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nTyvarN ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nTyvarN ↔ False) ∧
      (MMLnonT.nDtypeDecl = MMLnonT.nTyvarN ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nTyvarN ↔ False) ∧
      (MMLnonT.nDecls = MMLnonT.nTyvarN ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nTyvarN ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nTyvarN ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nTyvarN ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nTyvarN ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nTyvarN ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nTyvarN ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nTyvarN ↔ False) ∧
      (MMLnonT.nTypeName = MMLnonT.nTypeList2 ↔ False) ∧ (MMLnonT.nTypeName = MMLnonT.nTypeList1 ↔ False) ∧
      (MMLnonT.nTypeName = MMLnonT.nTypeDec ↔ False) ∧ (MMLnonT.nTypeName = MMLnonT.nTypeAbbrevDec ↔ False) ∧
      (MMLnonT.nTypeName = MMLnonT.nType ↔ False) ∧ (MMLnonT.nTypeName = MMLnonT.nTyVarList ↔ False) ∧
      (MMLnonT.nTypeName = MMLnonT.nTyOp ↔ False) ∧ (MMLnonT.nTypeName = MMLnonT.nTopLevelDecs ↔ False) ∧
      (MMLnonT.nTypeName = MMLnonT.nTbaseList ↔ False) ∧ (MMLnonT.nTypeName = MMLnonT.nTbase ↔ False) ∧
      (MMLnonT.nTypeName = MMLnonT.nStructure ↔ False) ∧ (MMLnonT.nTypeName = MMLnonT.nStructName ↔ False) ∧
      (MMLnonT.nTypeName = MMLnonT.nSpecLineList ↔ False) ∧ (MMLnonT.nTypeName = MMLnonT.nSpecLine ↔ False) ∧
      (MMLnonT.nTypeName = MMLnonT.nSignatureValue ↔ False) ∧ (MMLnonT.nTypeName = MMLnonT.nRelOps ↔ False) ∧
      (MMLnonT.nTypeName = MMLnonT.nPtuple ↔ False) ∧ (MMLnonT.nTypeName = MMLnonT.nPcons ↔ False) ∧
      (MMLnonT.nTypeName = MMLnonT.nPbaseList1 ↔ False) ∧ (MMLnonT.nTypeName = MMLnonT.nPbase ↔ False) ∧
      tail12
    let tail10 : Prop :=
      (MMLnonT.nTyvarN = MMLnonT.nDtypeCons ↔ False) ∧ (MMLnonT.nTyvarN = MMLnonT.nDecls ↔ False) ∧
      (MMLnonT.nTyvarN = MMLnonT.nDecl ↔ False) ∧ (MMLnonT.nTyvarN = MMLnonT.nDconstructor ↔ False) ∧
      (MMLnonT.nTyvarN = MMLnonT.nDType ↔ False) ∧ (MMLnonT.nTyvarN = MMLnonT.nConstructorName ↔ False) ∧
      (MMLnonT.nTyvarN = MMLnonT.nCompOps ↔ False) ∧ (MMLnonT.nTyvarN = MMLnonT.nAndFDecls ↔ False) ∧
      (MMLnonT.nTyvarN = MMLnonT.nAddOps ↔ False) ∧ (MMLnonT.nTypeName = MMLnonT.nTyvarN ↔ False) ∧
      (MMLnonT.nTypeList2 = MMLnonT.nTyvarN ↔ False) ∧ (MMLnonT.nTypeList1 = MMLnonT.nTyvarN ↔ False) ∧
      (MMLnonT.nTypeDec = MMLnonT.nTyvarN ↔ False) ∧ (MMLnonT.nTypeAbbrevDec = MMLnonT.nTyvarN ↔ False) ∧
      (MMLnonT.nType = MMLnonT.nTyvarN ↔ False) ∧ (MMLnonT.nTyVarList = MMLnonT.nTyvarN ↔ False) ∧
      (MMLnonT.nTyOp = MMLnonT.nTyvarN ↔ False) ∧ (MMLnonT.nTopLevelDecs = MMLnonT.nTyvarN ↔ False) ∧
      (MMLnonT.nTbaseList = MMLnonT.nTyvarN ↔ False) ∧ (MMLnonT.nTbase = MMLnonT.nTyvarN ↔ False) ∧
      (MMLnonT.nStructure = MMLnonT.nTyvarN ↔ False) ∧ (MMLnonT.nStructName = MMLnonT.nTyvarN ↔ False) ∧
      (MMLnonT.nSpecLineList = MMLnonT.nTyvarN ↔ False) ∧ (MMLnonT.nSpecLine = MMLnonT.nTyvarN ↔ False) ∧
      (MMLnonT.nSignatureValue = MMLnonT.nTyvarN ↔ False) ∧ (MMLnonT.nRelOps = MMLnonT.nTyvarN ↔ False) ∧
      (MMLnonT.nPtuple = MMLnonT.nTyvarN ↔ False) ∧ (MMLnonT.nPcons = MMLnonT.nTyvarN ↔ False) ∧
      (MMLnonT.nPbaseList1 = MMLnonT.nTyvarN ↔ False) ∧ (MMLnonT.nPbase = MMLnonT.nTyvarN ↔ False) ∧
      (MMLnonT.nPatternList = MMLnonT.nTyvarN ↔ False) ∧ (MMLnonT.nPattern = MMLnonT.nTyvarN ↔ False) ∧
      (MMLnonT.nPas = MMLnonT.nTyvarN ↔ False) ∧ (MMLnonT.nPapp = MMLnonT.nTyvarN ↔ False) ∧
      (MMLnonT.nPType = MMLnonT.nTyvarN ↔ False) ∧ (MMLnonT.nPTbase = MMLnonT.nTyvarN ↔ False) ∧
      (MMLnonT.nPEsfx = MMLnonT.nTyvarN ↔ False) ∧ (MMLnonT.nPEs = MMLnonT.nTyvarN ↔ False) ∧
      (MMLnonT.nPE = MMLnonT.nTyvarN ↔ False) ∧ (MMLnonT.nPConApp = MMLnonT.nTyvarN ↔ False) ∧
      (MMLnonT.nOptionalSignatureAscription = MMLnonT.nTyvarN ↔ False) ∧ (MMLnonT.nOptTypEqn = MMLnonT.nTyvarN ↔ False) ∧
      (MMLnonT.nOpID = MMLnonT.nTyvarN ↔ False) ∧ (MMLnonT.nNonETopLevelDecs = MMLnonT.nTyvarN ↔ False) ∧
      (MMLnonT.nMultOps = MMLnonT.nTyvarN ↔ False) ∧ (MMLnonT.nModPath = MMLnonT.nTyvarN ↔ False) ∧
      (MMLnonT.nListOps = MMLnonT.nTyvarN ↔ False) ∧ (MMLnonT.nLetDecs = MMLnonT.nTyvarN ↔ False) ∧
      (MMLnonT.nLetDec = MMLnonT.nTyvarN ↔ False) ∧ (MMLnonT.nFQV = MMLnonT.nTyvarN ↔ False) ∧
      tail11
    let tail9 : Prop :=
      (MMLnonT.nTyvarN = MMLnonT.nStructName ↔ False) ∧ (MMLnonT.nTyvarN = MMLnonT.nSpecLineList ↔ False) ∧
      (MMLnonT.nTyvarN = MMLnonT.nSpecLine ↔ False) ∧ (MMLnonT.nTyvarN = MMLnonT.nSignatureValue ↔ False) ∧
      (MMLnonT.nTyvarN = MMLnonT.nRelOps ↔ False) ∧ (MMLnonT.nTyvarN = MMLnonT.nPtuple ↔ False) ∧
      (MMLnonT.nTyvarN = MMLnonT.nPcons ↔ False) ∧ (MMLnonT.nTyvarN = MMLnonT.nPbaseList1 ↔ False) ∧
      (MMLnonT.nTyvarN = MMLnonT.nPbase ↔ False) ∧ (MMLnonT.nTyvarN = MMLnonT.nPatternList ↔ False) ∧
      (MMLnonT.nTyvarN = MMLnonT.nPattern ↔ False) ∧ (MMLnonT.nTyvarN = MMLnonT.nPas ↔ False) ∧
      (MMLnonT.nTyvarN = MMLnonT.nPapp ↔ False) ∧ (MMLnonT.nTyvarN = MMLnonT.nPType ↔ False) ∧
      (MMLnonT.nTyvarN = MMLnonT.nPTbase ↔ False) ∧ (MMLnonT.nTyvarN = MMLnonT.nPEsfx ↔ False) ∧
      (MMLnonT.nTyvarN = MMLnonT.nPEs ↔ False) ∧ (MMLnonT.nTyvarN = MMLnonT.nPE ↔ False) ∧
      (MMLnonT.nTyvarN = MMLnonT.nPConApp ↔ False) ∧ (MMLnonT.nTyvarN = MMLnonT.nOptionalSignatureAscription ↔ False) ∧
      (MMLnonT.nTyvarN = MMLnonT.nOptTypEqn ↔ False) ∧ (MMLnonT.nTyvarN = MMLnonT.nOpID ↔ False) ∧
      (MMLnonT.nTyvarN = MMLnonT.nNonETopLevelDecs ↔ False) ∧ (MMLnonT.nTyvarN = MMLnonT.nMultOps ↔ False) ∧
      (MMLnonT.nTyvarN = MMLnonT.nModPath ↔ False) ∧ (MMLnonT.nTyvarN = MMLnonT.nListOps ↔ False) ∧
      (MMLnonT.nTyvarN = MMLnonT.nLetDecs ↔ False) ∧ (MMLnonT.nTyvarN = MMLnonT.nLetDec ↔ False) ∧
      (MMLnonT.nTyvarN = MMLnonT.nFQV ↔ False) ∧ (MMLnonT.nTyvarN = MMLnonT.nFDecl ↔ False) ∧
      (MMLnonT.nTyvarN = MMLnonT.nEtyped ↔ False) ∧ (MMLnonT.nTyvarN = MMLnonT.nEtuple ↔ False) ∧
      (MMLnonT.nTyvarN = MMLnonT.nEseq ↔ False) ∧ (MMLnonT.nTyvarN = MMLnonT.nErel ↔ False) ∧
      (MMLnonT.nTyvarN = MMLnonT.nEmult ↔ False) ∧ (MMLnonT.nTyvarN = MMLnonT.nElogicOR ↔ False) ∧
      (MMLnonT.nTyvarN = MMLnonT.nElogicAND ↔ False) ∧ (MMLnonT.nTyvarN = MMLnonT.nEliteral ↔ False) ∧
      (MMLnonT.nTyvarN = MMLnonT.nElistop ↔ False) ∧ (MMLnonT.nTyvarN = MMLnonT.nElist2 ↔ False) ∧
      (MMLnonT.nTyvarN = MMLnonT.nElist1 ↔ False) ∧ (MMLnonT.nTyvarN = MMLnonT.nEhandle ↔ False) ∧
      (MMLnonT.nTyvarN = MMLnonT.nEcomp ↔ False) ∧ (MMLnonT.nTyvarN = MMLnonT.nEbefore ↔ False) ∧
      (MMLnonT.nTyvarN = MMLnonT.nEbase ↔ False) ∧ (MMLnonT.nTyvarN = MMLnonT.nEapp ↔ False) ∧
      (MMLnonT.nTyvarN = MMLnonT.nEadd ↔ False) ∧ (MMLnonT.nTyvarN = MMLnonT.nE ↔ False) ∧
      (MMLnonT.nTyvarN = MMLnonT.nDtypeDecls ↔ False) ∧ (MMLnonT.nTyvarN = MMLnonT.nDtypeDecl ↔ False) ∧
      tail10
    let tail8 : Prop :=
      (MMLnonT.nOpID = MMLnonT.nUQConstructorName ↔ False) ∧ (MMLnonT.nNonETopLevelDecs = MMLnonT.nUQConstructorName ↔ False) ∧
      (MMLnonT.nMultOps = MMLnonT.nUQConstructorName ↔ False) ∧ (MMLnonT.nModPath = MMLnonT.nUQConstructorName ↔ False) ∧
      (MMLnonT.nListOps = MMLnonT.nUQConstructorName ↔ False) ∧ (MMLnonT.nLetDecs = MMLnonT.nUQConstructorName ↔ False) ∧
      (MMLnonT.nLetDec = MMLnonT.nUQConstructorName ↔ False) ∧ (MMLnonT.nFQV = MMLnonT.nUQConstructorName ↔ False) ∧
      (MMLnonT.nFDecl = MMLnonT.nUQConstructorName ↔ False) ∧ (MMLnonT.nEtyped = MMLnonT.nUQConstructorName ↔ False) ∧
      (MMLnonT.nEtuple = MMLnonT.nUQConstructorName ↔ False) ∧ (MMLnonT.nEseq = MMLnonT.nUQConstructorName ↔ False) ∧
      (MMLnonT.nErel = MMLnonT.nUQConstructorName ↔ False) ∧ (MMLnonT.nEmult = MMLnonT.nUQConstructorName ↔ False) ∧
      (MMLnonT.nElogicOR = MMLnonT.nUQConstructorName ↔ False) ∧ (MMLnonT.nElogicAND = MMLnonT.nUQConstructorName ↔ False) ∧
      (MMLnonT.nEliteral = MMLnonT.nUQConstructorName ↔ False) ∧ (MMLnonT.nElistop = MMLnonT.nUQConstructorName ↔ False) ∧
      (MMLnonT.nElist2 = MMLnonT.nUQConstructorName ↔ False) ∧ (MMLnonT.nElist1 = MMLnonT.nUQConstructorName ↔ False) ∧
      (MMLnonT.nEhandle = MMLnonT.nUQConstructorName ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nUQConstructorName ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nUQConstructorName ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nUQConstructorName ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nUQConstructorName ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nUQConstructorName ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nUQConstructorName ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nUQConstructorName ↔ False) ∧
      (MMLnonT.nDtypeDecl = MMLnonT.nUQConstructorName ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nUQConstructorName ↔ False) ∧
      (MMLnonT.nDecls = MMLnonT.nUQConstructorName ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nUQConstructorName ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nUQConstructorName ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nUQConstructorName ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nUQConstructorName ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nUQConstructorName ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nUQConstructorName ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nUQConstructorName ↔ False) ∧
      (MMLnonT.nTyvarN = MMLnonT.nTypeName ↔ False) ∧ (MMLnonT.nTyvarN = MMLnonT.nTypeList2 ↔ False) ∧
      (MMLnonT.nTyvarN = MMLnonT.nTypeList1 ↔ False) ∧ (MMLnonT.nTyvarN = MMLnonT.nTypeDec ↔ False) ∧
      (MMLnonT.nTyvarN = MMLnonT.nTypeAbbrevDec ↔ False) ∧ (MMLnonT.nTyvarN = MMLnonT.nType ↔ False) ∧
      (MMLnonT.nTyvarN = MMLnonT.nTyVarList ↔ False) ∧ (MMLnonT.nTyvarN = MMLnonT.nTyOp ↔ False) ∧
      (MMLnonT.nTyvarN = MMLnonT.nTopLevelDecs ↔ False) ∧ (MMLnonT.nTyvarN = MMLnonT.nTbaseList ↔ False) ∧
      (MMLnonT.nTyvarN = MMLnonT.nTbase ↔ False) ∧ (MMLnonT.nTyvarN = MMLnonT.nStructure ↔ False) ∧
      tail9
    let tail7 : Prop :=
      (MMLnonT.nUQConstructorName = MMLnonT.nEbefore ↔ False) ∧ (MMLnonT.nUQConstructorName = MMLnonT.nEbase ↔ False) ∧
      (MMLnonT.nUQConstructorName = MMLnonT.nEapp ↔ False) ∧ (MMLnonT.nUQConstructorName = MMLnonT.nEadd ↔ False) ∧
      (MMLnonT.nUQConstructorName = MMLnonT.nE ↔ False) ∧ (MMLnonT.nUQConstructorName = MMLnonT.nDtypeDecls ↔ False) ∧
      (MMLnonT.nUQConstructorName = MMLnonT.nDtypeDecl ↔ False) ∧ (MMLnonT.nUQConstructorName = MMLnonT.nDtypeCons ↔ False) ∧
      (MMLnonT.nUQConstructorName = MMLnonT.nDecls ↔ False) ∧ (MMLnonT.nUQConstructorName = MMLnonT.nDecl ↔ False) ∧
      (MMLnonT.nUQConstructorName = MMLnonT.nDconstructor ↔ False) ∧ (MMLnonT.nUQConstructorName = MMLnonT.nDType ↔ False) ∧
      (MMLnonT.nUQConstructorName = MMLnonT.nConstructorName ↔ False) ∧ (MMLnonT.nUQConstructorName = MMLnonT.nCompOps ↔ False) ∧
      (MMLnonT.nUQConstructorName = MMLnonT.nAndFDecls ↔ False) ∧ (MMLnonT.nUQConstructorName = MMLnonT.nAddOps ↔ False) ∧
      (MMLnonT.nTyvarN = MMLnonT.nUQConstructorName ↔ False) ∧ (MMLnonT.nTypeName = MMLnonT.nUQConstructorName ↔ False) ∧
      (MMLnonT.nTypeList2 = MMLnonT.nUQConstructorName ↔ False) ∧ (MMLnonT.nTypeList1 = MMLnonT.nUQConstructorName ↔ False) ∧
      (MMLnonT.nTypeDec = MMLnonT.nUQConstructorName ↔ False) ∧ (MMLnonT.nTypeAbbrevDec = MMLnonT.nUQConstructorName ↔ False) ∧
      (MMLnonT.nType = MMLnonT.nUQConstructorName ↔ False) ∧ (MMLnonT.nTyVarList = MMLnonT.nUQConstructorName ↔ False) ∧
      (MMLnonT.nTyOp = MMLnonT.nUQConstructorName ↔ False) ∧ (MMLnonT.nTopLevelDecs = MMLnonT.nUQConstructorName ↔ False) ∧
      (MMLnonT.nTbaseList = MMLnonT.nUQConstructorName ↔ False) ∧ (MMLnonT.nTbase = MMLnonT.nUQConstructorName ↔ False) ∧
      (MMLnonT.nStructure = MMLnonT.nUQConstructorName ↔ False) ∧ (MMLnonT.nStructName = MMLnonT.nUQConstructorName ↔ False) ∧
      (MMLnonT.nSpecLineList = MMLnonT.nUQConstructorName ↔ False) ∧ (MMLnonT.nSpecLine = MMLnonT.nUQConstructorName ↔ False) ∧
      (MMLnonT.nSignatureValue = MMLnonT.nUQConstructorName ↔ False) ∧ (MMLnonT.nRelOps = MMLnonT.nUQConstructorName ↔ False) ∧
      (MMLnonT.nPtuple = MMLnonT.nUQConstructorName ↔ False) ∧ (MMLnonT.nPcons = MMLnonT.nUQConstructorName ↔ False) ∧
      (MMLnonT.nPbaseList1 = MMLnonT.nUQConstructorName ↔ False) ∧ (MMLnonT.nPbase = MMLnonT.nUQConstructorName ↔ False) ∧
      (MMLnonT.nPatternList = MMLnonT.nUQConstructorName ↔ False) ∧ (MMLnonT.nPattern = MMLnonT.nUQConstructorName ↔ False) ∧
      (MMLnonT.nPas = MMLnonT.nUQConstructorName ↔ False) ∧ (MMLnonT.nPapp = MMLnonT.nUQConstructorName ↔ False) ∧
      (MMLnonT.nPType = MMLnonT.nUQConstructorName ↔ False) ∧ (MMLnonT.nPTbase = MMLnonT.nUQConstructorName ↔ False) ∧
      (MMLnonT.nPEsfx = MMLnonT.nUQConstructorName ↔ False) ∧ (MMLnonT.nPEs = MMLnonT.nUQConstructorName ↔ False) ∧
      (MMLnonT.nPE = MMLnonT.nUQConstructorName ↔ False) ∧ (MMLnonT.nPConApp = MMLnonT.nUQConstructorName ↔ False) ∧
      (MMLnonT.nOptionalSignatureAscription = MMLnonT.nUQConstructorName ↔ False) ∧ (MMLnonT.nOptTypEqn = MMLnonT.nUQConstructorName ↔ False) ∧
      tail8
    let tail6 : Prop :=
      (MMLnonT.nUQConstructorName = MMLnonT.nType ↔ False) ∧ (MMLnonT.nUQConstructorName = MMLnonT.nTyVarList ↔ False) ∧
      (MMLnonT.nUQConstructorName = MMLnonT.nTyOp ↔ False) ∧ (MMLnonT.nUQConstructorName = MMLnonT.nTopLevelDecs ↔ False) ∧
      (MMLnonT.nUQConstructorName = MMLnonT.nTbaseList ↔ False) ∧ (MMLnonT.nUQConstructorName = MMLnonT.nTbase ↔ False) ∧
      (MMLnonT.nUQConstructorName = MMLnonT.nStructure ↔ False) ∧ (MMLnonT.nUQConstructorName = MMLnonT.nStructName ↔ False) ∧
      (MMLnonT.nUQConstructorName = MMLnonT.nSpecLineList ↔ False) ∧ (MMLnonT.nUQConstructorName = MMLnonT.nSpecLine ↔ False) ∧
      (MMLnonT.nUQConstructorName = MMLnonT.nSignatureValue ↔ False) ∧ (MMLnonT.nUQConstructorName = MMLnonT.nRelOps ↔ False) ∧
      (MMLnonT.nUQConstructorName = MMLnonT.nPtuple ↔ False) ∧ (MMLnonT.nUQConstructorName = MMLnonT.nPcons ↔ False) ∧
      (MMLnonT.nUQConstructorName = MMLnonT.nPbaseList1 ↔ False) ∧ (MMLnonT.nUQConstructorName = MMLnonT.nPbase ↔ False) ∧
      (MMLnonT.nUQConstructorName = MMLnonT.nPatternList ↔ False) ∧ (MMLnonT.nUQConstructorName = MMLnonT.nPattern ↔ False) ∧
      (MMLnonT.nUQConstructorName = MMLnonT.nPas ↔ False) ∧ (MMLnonT.nUQConstructorName = MMLnonT.nPapp ↔ False) ∧
      (MMLnonT.nUQConstructorName = MMLnonT.nPType ↔ False) ∧ (MMLnonT.nUQConstructorName = MMLnonT.nPTbase ↔ False) ∧
      (MMLnonT.nUQConstructorName = MMLnonT.nPEsfx ↔ False) ∧ (MMLnonT.nUQConstructorName = MMLnonT.nPEs ↔ False) ∧
      (MMLnonT.nUQConstructorName = MMLnonT.nPE ↔ False) ∧ (MMLnonT.nUQConstructorName = MMLnonT.nPConApp ↔ False) ∧
      (MMLnonT.nUQConstructorName = MMLnonT.nOptionalSignatureAscription ↔ False) ∧ (MMLnonT.nUQConstructorName = MMLnonT.nOptTypEqn ↔ False) ∧
      (MMLnonT.nUQConstructorName = MMLnonT.nOpID ↔ False) ∧ (MMLnonT.nUQConstructorName = MMLnonT.nNonETopLevelDecs ↔ False) ∧
      (MMLnonT.nUQConstructorName = MMLnonT.nMultOps ↔ False) ∧ (MMLnonT.nUQConstructorName = MMLnonT.nModPath ↔ False) ∧
      (MMLnonT.nUQConstructorName = MMLnonT.nListOps ↔ False) ∧ (MMLnonT.nUQConstructorName = MMLnonT.nLetDecs ↔ False) ∧
      (MMLnonT.nUQConstructorName = MMLnonT.nLetDec ↔ False) ∧ (MMLnonT.nUQConstructorName = MMLnonT.nFQV ↔ False) ∧
      (MMLnonT.nUQConstructorName = MMLnonT.nFDecl ↔ False) ∧ (MMLnonT.nUQConstructorName = MMLnonT.nEtyped ↔ False) ∧
      (MMLnonT.nUQConstructorName = MMLnonT.nEtuple ↔ False) ∧ (MMLnonT.nUQConstructorName = MMLnonT.nEseq ↔ False) ∧
      (MMLnonT.nUQConstructorName = MMLnonT.nErel ↔ False) ∧ (MMLnonT.nUQConstructorName = MMLnonT.nEmult ↔ False) ∧
      (MMLnonT.nUQConstructorName = MMLnonT.nElogicOR ↔ False) ∧ (MMLnonT.nUQConstructorName = MMLnonT.nElogicAND ↔ False) ∧
      (MMLnonT.nUQConstructorName = MMLnonT.nEliteral ↔ False) ∧ (MMLnonT.nUQConstructorName = MMLnonT.nElistop ↔ False) ∧
      (MMLnonT.nUQConstructorName = MMLnonT.nElist2 ↔ False) ∧ (MMLnonT.nUQConstructorName = MMLnonT.nElist1 ↔ False) ∧
      (MMLnonT.nUQConstructorName = MMLnonT.nEhandle ↔ False) ∧ (MMLnonT.nUQConstructorName = MMLnonT.nEcomp ↔ False) ∧
      tail7
    let tail5 : Prop :=
      (MMLnonT.nPEsfx = MMLnonT.nUQTyOp ↔ False) ∧ (MMLnonT.nPEs = MMLnonT.nUQTyOp ↔ False) ∧
      (MMLnonT.nPE = MMLnonT.nUQTyOp ↔ False) ∧ (MMLnonT.nPConApp = MMLnonT.nUQTyOp ↔ False) ∧
      (MMLnonT.nOptionalSignatureAscription = MMLnonT.nUQTyOp ↔ False) ∧ (MMLnonT.nOptTypEqn = MMLnonT.nUQTyOp ↔ False) ∧
      (MMLnonT.nOpID = MMLnonT.nUQTyOp ↔ False) ∧ (MMLnonT.nNonETopLevelDecs = MMLnonT.nUQTyOp ↔ False) ∧
      (MMLnonT.nMultOps = MMLnonT.nUQTyOp ↔ False) ∧ (MMLnonT.nModPath = MMLnonT.nUQTyOp ↔ False) ∧
      (MMLnonT.nListOps = MMLnonT.nUQTyOp ↔ False) ∧ (MMLnonT.nLetDecs = MMLnonT.nUQTyOp ↔ False) ∧
      (MMLnonT.nLetDec = MMLnonT.nUQTyOp ↔ False) ∧ (MMLnonT.nFQV = MMLnonT.nUQTyOp ↔ False) ∧
      (MMLnonT.nFDecl = MMLnonT.nUQTyOp ↔ False) ∧ (MMLnonT.nEtyped = MMLnonT.nUQTyOp ↔ False) ∧
      (MMLnonT.nEtuple = MMLnonT.nUQTyOp ↔ False) ∧ (MMLnonT.nEseq = MMLnonT.nUQTyOp ↔ False) ∧
      (MMLnonT.nErel = MMLnonT.nUQTyOp ↔ False) ∧ (MMLnonT.nEmult = MMLnonT.nUQTyOp ↔ False) ∧
      (MMLnonT.nElogicOR = MMLnonT.nUQTyOp ↔ False) ∧ (MMLnonT.nElogicAND = MMLnonT.nUQTyOp ↔ False) ∧
      (MMLnonT.nEliteral = MMLnonT.nUQTyOp ↔ False) ∧ (MMLnonT.nElistop = MMLnonT.nUQTyOp ↔ False) ∧
      (MMLnonT.nElist2 = MMLnonT.nUQTyOp ↔ False) ∧ (MMLnonT.nElist1 = MMLnonT.nUQTyOp ↔ False) ∧
      (MMLnonT.nEhandle = MMLnonT.nUQTyOp ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nUQTyOp ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nUQTyOp ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nUQTyOp ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nUQTyOp ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nUQTyOp ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nUQTyOp ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nUQTyOp ↔ False) ∧
      (MMLnonT.nDtypeDecl = MMLnonT.nUQTyOp ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nUQTyOp ↔ False) ∧
      (MMLnonT.nDecls = MMLnonT.nUQTyOp ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nUQTyOp ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nUQTyOp ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nUQTyOp ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nUQTyOp ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nUQTyOp ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nUQTyOp ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nUQTyOp ↔ False) ∧
      (MMLnonT.nUQConstructorName = MMLnonT.nTyvarN ↔ False) ∧ (MMLnonT.nUQConstructorName = MMLnonT.nTypeName ↔ False) ∧
      (MMLnonT.nUQConstructorName = MMLnonT.nTypeList2 ↔ False) ∧ (MMLnonT.nUQConstructorName = MMLnonT.nTypeList1 ↔ False) ∧
      (MMLnonT.nUQConstructorName = MMLnonT.nTypeDec ↔ False) ∧ (MMLnonT.nUQConstructorName = MMLnonT.nTypeAbbrevDec ↔ False) ∧
      tail6
    let tail4 : Prop :=
      (MMLnonT.nUQTyOp = MMLnonT.nElistop ↔ False) ∧ (MMLnonT.nUQTyOp = MMLnonT.nElist2 ↔ False) ∧
      (MMLnonT.nUQTyOp = MMLnonT.nElist1 ↔ False) ∧ (MMLnonT.nUQTyOp = MMLnonT.nEhandle ↔ False) ∧
      (MMLnonT.nUQTyOp = MMLnonT.nEcomp ↔ False) ∧ (MMLnonT.nUQTyOp = MMLnonT.nEbefore ↔ False) ∧
      (MMLnonT.nUQTyOp = MMLnonT.nEbase ↔ False) ∧ (MMLnonT.nUQTyOp = MMLnonT.nEapp ↔ False) ∧
      (MMLnonT.nUQTyOp = MMLnonT.nEadd ↔ False) ∧ (MMLnonT.nUQTyOp = MMLnonT.nE ↔ False) ∧
      (MMLnonT.nUQTyOp = MMLnonT.nDtypeDecls ↔ False) ∧ (MMLnonT.nUQTyOp = MMLnonT.nDtypeDecl ↔ False) ∧
      (MMLnonT.nUQTyOp = MMLnonT.nDtypeCons ↔ False) ∧ (MMLnonT.nUQTyOp = MMLnonT.nDecls ↔ False) ∧
      (MMLnonT.nUQTyOp = MMLnonT.nDecl ↔ False) ∧ (MMLnonT.nUQTyOp = MMLnonT.nDconstructor ↔ False) ∧
      (MMLnonT.nUQTyOp = MMLnonT.nDType ↔ False) ∧ (MMLnonT.nUQTyOp = MMLnonT.nConstructorName ↔ False) ∧
      (MMLnonT.nUQTyOp = MMLnonT.nCompOps ↔ False) ∧ (MMLnonT.nUQTyOp = MMLnonT.nAndFDecls ↔ False) ∧
      (MMLnonT.nUQTyOp = MMLnonT.nAddOps ↔ False) ∧ (MMLnonT.nUQConstructorName = MMLnonT.nUQTyOp ↔ False) ∧
      (MMLnonT.nTyvarN = MMLnonT.nUQTyOp ↔ False) ∧ (MMLnonT.nTypeName = MMLnonT.nUQTyOp ↔ False) ∧
      (MMLnonT.nTypeList2 = MMLnonT.nUQTyOp ↔ False) ∧ (MMLnonT.nTypeList1 = MMLnonT.nUQTyOp ↔ False) ∧
      (MMLnonT.nTypeDec = MMLnonT.nUQTyOp ↔ False) ∧ (MMLnonT.nTypeAbbrevDec = MMLnonT.nUQTyOp ↔ False) ∧
      (MMLnonT.nType = MMLnonT.nUQTyOp ↔ False) ∧ (MMLnonT.nTyVarList = MMLnonT.nUQTyOp ↔ False) ∧
      (MMLnonT.nTyOp = MMLnonT.nUQTyOp ↔ False) ∧ (MMLnonT.nTopLevelDecs = MMLnonT.nUQTyOp ↔ False) ∧
      (MMLnonT.nTbaseList = MMLnonT.nUQTyOp ↔ False) ∧ (MMLnonT.nTbase = MMLnonT.nUQTyOp ↔ False) ∧
      (MMLnonT.nStructure = MMLnonT.nUQTyOp ↔ False) ∧ (MMLnonT.nStructName = MMLnonT.nUQTyOp ↔ False) ∧
      (MMLnonT.nSpecLineList = MMLnonT.nUQTyOp ↔ False) ∧ (MMLnonT.nSpecLine = MMLnonT.nUQTyOp ↔ False) ∧
      (MMLnonT.nSignatureValue = MMLnonT.nUQTyOp ↔ False) ∧ (MMLnonT.nRelOps = MMLnonT.nUQTyOp ↔ False) ∧
      (MMLnonT.nPtuple = MMLnonT.nUQTyOp ↔ False) ∧ (MMLnonT.nPcons = MMLnonT.nUQTyOp ↔ False) ∧
      (MMLnonT.nPbaseList1 = MMLnonT.nUQTyOp ↔ False) ∧ (MMLnonT.nPbase = MMLnonT.nUQTyOp ↔ False) ∧
      (MMLnonT.nPatternList = MMLnonT.nUQTyOp ↔ False) ∧ (MMLnonT.nPattern = MMLnonT.nUQTyOp ↔ False) ∧
      (MMLnonT.nPas = MMLnonT.nUQTyOp ↔ False) ∧ (MMLnonT.nPapp = MMLnonT.nUQTyOp ↔ False) ∧
      (MMLnonT.nPType = MMLnonT.nUQTyOp ↔ False) ∧ (MMLnonT.nPTbase = MMLnonT.nUQTyOp ↔ False) ∧
      tail5
    let tail3 : Prop :=
      (MMLnonT.nUQTyOp = MMLnonT.nTypeName ↔ False) ∧ (MMLnonT.nUQTyOp = MMLnonT.nTypeList2 ↔ False) ∧
      (MMLnonT.nUQTyOp = MMLnonT.nTypeList1 ↔ False) ∧ (MMLnonT.nUQTyOp = MMLnonT.nTypeDec ↔ False) ∧
      (MMLnonT.nUQTyOp = MMLnonT.nTypeAbbrevDec ↔ False) ∧ (MMLnonT.nUQTyOp = MMLnonT.nType ↔ False) ∧
      (MMLnonT.nUQTyOp = MMLnonT.nTyVarList ↔ False) ∧ (MMLnonT.nUQTyOp = MMLnonT.nTyOp ↔ False) ∧
      (MMLnonT.nUQTyOp = MMLnonT.nTopLevelDecs ↔ False) ∧ (MMLnonT.nUQTyOp = MMLnonT.nTbaseList ↔ False) ∧
      (MMLnonT.nUQTyOp = MMLnonT.nTbase ↔ False) ∧ (MMLnonT.nUQTyOp = MMLnonT.nStructure ↔ False) ∧
      (MMLnonT.nUQTyOp = MMLnonT.nStructName ↔ False) ∧ (MMLnonT.nUQTyOp = MMLnonT.nSpecLineList ↔ False) ∧
      (MMLnonT.nUQTyOp = MMLnonT.nSpecLine ↔ False) ∧ (MMLnonT.nUQTyOp = MMLnonT.nSignatureValue ↔ False) ∧
      (MMLnonT.nUQTyOp = MMLnonT.nRelOps ↔ False) ∧ (MMLnonT.nUQTyOp = MMLnonT.nPtuple ↔ False) ∧
      (MMLnonT.nUQTyOp = MMLnonT.nPcons ↔ False) ∧ (MMLnonT.nUQTyOp = MMLnonT.nPbaseList1 ↔ False) ∧
      (MMLnonT.nUQTyOp = MMLnonT.nPbase ↔ False) ∧ (MMLnonT.nUQTyOp = MMLnonT.nPatternList ↔ False) ∧
      (MMLnonT.nUQTyOp = MMLnonT.nPattern ↔ False) ∧ (MMLnonT.nUQTyOp = MMLnonT.nPas ↔ False) ∧
      (MMLnonT.nUQTyOp = MMLnonT.nPapp ↔ False) ∧ (MMLnonT.nUQTyOp = MMLnonT.nPType ↔ False) ∧
      (MMLnonT.nUQTyOp = MMLnonT.nPTbase ↔ False) ∧ (MMLnonT.nUQTyOp = MMLnonT.nPEsfx ↔ False) ∧
      (MMLnonT.nUQTyOp = MMLnonT.nPEs ↔ False) ∧ (MMLnonT.nUQTyOp = MMLnonT.nPE ↔ False) ∧
      (MMLnonT.nUQTyOp = MMLnonT.nPConApp ↔ False) ∧ (MMLnonT.nUQTyOp = MMLnonT.nOptionalSignatureAscription ↔ False) ∧
      (MMLnonT.nUQTyOp = MMLnonT.nOptTypEqn ↔ False) ∧ (MMLnonT.nUQTyOp = MMLnonT.nOpID ↔ False) ∧
      (MMLnonT.nUQTyOp = MMLnonT.nNonETopLevelDecs ↔ False) ∧ (MMLnonT.nUQTyOp = MMLnonT.nMultOps ↔ False) ∧
      (MMLnonT.nUQTyOp = MMLnonT.nModPath ↔ False) ∧ (MMLnonT.nUQTyOp = MMLnonT.nListOps ↔ False) ∧
      (MMLnonT.nUQTyOp = MMLnonT.nLetDecs ↔ False) ∧ (MMLnonT.nUQTyOp = MMLnonT.nLetDec ↔ False) ∧
      (MMLnonT.nUQTyOp = MMLnonT.nFQV ↔ False) ∧ (MMLnonT.nUQTyOp = MMLnonT.nFDecl ↔ False) ∧
      (MMLnonT.nUQTyOp = MMLnonT.nEtyped ↔ False) ∧ (MMLnonT.nUQTyOp = MMLnonT.nEtuple ↔ False) ∧
      (MMLnonT.nUQTyOp = MMLnonT.nEseq ↔ False) ∧ (MMLnonT.nUQTyOp = MMLnonT.nErel ↔ False) ∧
      (MMLnonT.nUQTyOp = MMLnonT.nEmult ↔ False) ∧ (MMLnonT.nUQTyOp = MMLnonT.nElogicOR ↔ False) ∧
      (MMLnonT.nUQTyOp = MMLnonT.nElogicAND ↔ False) ∧ (MMLnonT.nUQTyOp = MMLnonT.nEliteral ↔ False) ∧
      tail4
    let tail2 : Prop :=
      (MMLnonT.nPas = MMLnonT.nV ↔ False) ∧ (MMLnonT.nPapp = MMLnonT.nV ↔ False) ∧
      (MMLnonT.nPType = MMLnonT.nV ↔ False) ∧ (MMLnonT.nPTbase = MMLnonT.nV ↔ False) ∧
      (MMLnonT.nPEsfx = MMLnonT.nV ↔ False) ∧ (MMLnonT.nPEs = MMLnonT.nV ↔ False) ∧
      (MMLnonT.nPE = MMLnonT.nV ↔ False) ∧ (MMLnonT.nPConApp = MMLnonT.nV ↔ False) ∧
      (MMLnonT.nOptionalSignatureAscription = MMLnonT.nV ↔ False) ∧ (MMLnonT.nOptTypEqn = MMLnonT.nV ↔ False) ∧
      (MMLnonT.nOpID = MMLnonT.nV ↔ False) ∧ (MMLnonT.nNonETopLevelDecs = MMLnonT.nV ↔ False) ∧
      (MMLnonT.nMultOps = MMLnonT.nV ↔ False) ∧ (MMLnonT.nModPath = MMLnonT.nV ↔ False) ∧
      (MMLnonT.nListOps = MMLnonT.nV ↔ False) ∧ (MMLnonT.nLetDecs = MMLnonT.nV ↔ False) ∧
      (MMLnonT.nLetDec = MMLnonT.nV ↔ False) ∧ (MMLnonT.nFQV = MMLnonT.nV ↔ False) ∧
      (MMLnonT.nFDecl = MMLnonT.nV ↔ False) ∧ (MMLnonT.nEtyped = MMLnonT.nV ↔ False) ∧
      (MMLnonT.nEtuple = MMLnonT.nV ↔ False) ∧ (MMLnonT.nEseq = MMLnonT.nV ↔ False) ∧
      (MMLnonT.nErel = MMLnonT.nV ↔ False) ∧ (MMLnonT.nEmult = MMLnonT.nV ↔ False) ∧
      (MMLnonT.nElogicOR = MMLnonT.nV ↔ False) ∧ (MMLnonT.nElogicAND = MMLnonT.nV ↔ False) ∧
      (MMLnonT.nEliteral = MMLnonT.nV ↔ False) ∧ (MMLnonT.nElistop = MMLnonT.nV ↔ False) ∧
      (MMLnonT.nElist2 = MMLnonT.nV ↔ False) ∧ (MMLnonT.nElist1 = MMLnonT.nV ↔ False) ∧
      (MMLnonT.nEhandle = MMLnonT.nV ↔ False) ∧ (MMLnonT.nEcomp = MMLnonT.nV ↔ False) ∧
      (MMLnonT.nEbefore = MMLnonT.nV ↔ False) ∧ (MMLnonT.nEbase = MMLnonT.nV ↔ False) ∧
      (MMLnonT.nEapp = MMLnonT.nV ↔ False) ∧ (MMLnonT.nEadd = MMLnonT.nV ↔ False) ∧
      (MMLnonT.nE = MMLnonT.nV ↔ False) ∧ (MMLnonT.nDtypeDecls = MMLnonT.nV ↔ False) ∧
      (MMLnonT.nDtypeDecl = MMLnonT.nV ↔ False) ∧ (MMLnonT.nDtypeCons = MMLnonT.nV ↔ False) ∧
      (MMLnonT.nDecls = MMLnonT.nV ↔ False) ∧ (MMLnonT.nDecl = MMLnonT.nV ↔ False) ∧
      (MMLnonT.nDconstructor = MMLnonT.nV ↔ False) ∧ (MMLnonT.nDType = MMLnonT.nV ↔ False) ∧
      (MMLnonT.nConstructorName = MMLnonT.nV ↔ False) ∧ (MMLnonT.nCompOps = MMLnonT.nV ↔ False) ∧
      (MMLnonT.nAndFDecls = MMLnonT.nV ↔ False) ∧ (MMLnonT.nAddOps = MMLnonT.nV ↔ False) ∧
      (MMLnonT.nUQTyOp = MMLnonT.nUQConstructorName ↔ False) ∧ (MMLnonT.nUQTyOp = MMLnonT.nTyvarN ↔ False) ∧
      tail3
    let tail1 : Prop :=
      (MMLnonT.nV = MMLnonT.nElogicOR ↔ False) ∧ (MMLnonT.nV = MMLnonT.nElogicAND ↔ False) ∧
      (MMLnonT.nV = MMLnonT.nEliteral ↔ False) ∧ (MMLnonT.nV = MMLnonT.nElistop ↔ False) ∧
      (MMLnonT.nV = MMLnonT.nElist2 ↔ False) ∧ (MMLnonT.nV = MMLnonT.nElist1 ↔ False) ∧
      (MMLnonT.nV = MMLnonT.nEhandle ↔ False) ∧ (MMLnonT.nV = MMLnonT.nEcomp ↔ False) ∧
      (MMLnonT.nV = MMLnonT.nEbefore ↔ False) ∧ (MMLnonT.nV = MMLnonT.nEbase ↔ False) ∧
      (MMLnonT.nV = MMLnonT.nEapp ↔ False) ∧ (MMLnonT.nV = MMLnonT.nEadd ↔ False) ∧
      (MMLnonT.nV = MMLnonT.nE ↔ False) ∧ (MMLnonT.nV = MMLnonT.nDtypeDecls ↔ False) ∧
      (MMLnonT.nV = MMLnonT.nDtypeDecl ↔ False) ∧ (MMLnonT.nV = MMLnonT.nDtypeCons ↔ False) ∧
      (MMLnonT.nV = MMLnonT.nDecls ↔ False) ∧ (MMLnonT.nV = MMLnonT.nDecl ↔ False) ∧
      (MMLnonT.nV = MMLnonT.nDconstructor ↔ False) ∧ (MMLnonT.nV = MMLnonT.nDType ↔ False) ∧
      (MMLnonT.nV = MMLnonT.nConstructorName ↔ False) ∧ (MMLnonT.nV = MMLnonT.nCompOps ↔ False) ∧
      (MMLnonT.nV = MMLnonT.nAndFDecls ↔ False) ∧ (MMLnonT.nV = MMLnonT.nAddOps ↔ False) ∧
      (MMLnonT.nUQTyOp = MMLnonT.nV ↔ False) ∧ (MMLnonT.nUQConstructorName = MMLnonT.nV ↔ False) ∧
      (MMLnonT.nTyvarN = MMLnonT.nV ↔ False) ∧ (MMLnonT.nTypeName = MMLnonT.nV ↔ False) ∧
      (MMLnonT.nTypeList2 = MMLnonT.nV ↔ False) ∧ (MMLnonT.nTypeList1 = MMLnonT.nV ↔ False) ∧
      (MMLnonT.nTypeDec = MMLnonT.nV ↔ False) ∧ (MMLnonT.nTypeAbbrevDec = MMLnonT.nV ↔ False) ∧
      (MMLnonT.nType = MMLnonT.nV ↔ False) ∧ (MMLnonT.nTyVarList = MMLnonT.nV ↔ False) ∧
      (MMLnonT.nTyOp = MMLnonT.nV ↔ False) ∧ (MMLnonT.nTopLevelDecs = MMLnonT.nV ↔ False) ∧
      (MMLnonT.nTbaseList = MMLnonT.nV ↔ False) ∧ (MMLnonT.nTbase = MMLnonT.nV ↔ False) ∧
      (MMLnonT.nStructure = MMLnonT.nV ↔ False) ∧ (MMLnonT.nStructName = MMLnonT.nV ↔ False) ∧
      (MMLnonT.nSpecLineList = MMLnonT.nV ↔ False) ∧ (MMLnonT.nSpecLine = MMLnonT.nV ↔ False) ∧
      (MMLnonT.nSignatureValue = MMLnonT.nV ↔ False) ∧ (MMLnonT.nRelOps = MMLnonT.nV ↔ False) ∧
      (MMLnonT.nPtuple = MMLnonT.nV ↔ False) ∧ (MMLnonT.nPcons = MMLnonT.nV ↔ False) ∧
      (MMLnonT.nPbaseList1 = MMLnonT.nV ↔ False) ∧ (MMLnonT.nPbase = MMLnonT.nV ↔ False) ∧
      (MMLnonT.nPatternList = MMLnonT.nV ↔ False) ∧ (MMLnonT.nPattern = MMLnonT.nV ↔ False) ∧
      tail2
    (MMLnonT.nV = MMLnonT.nUQTyOp ↔ False) ∧ (MMLnonT.nV = MMLnonT.nUQConstructorName ↔ False) ∧
      (MMLnonT.nV = MMLnonT.nTyvarN ↔ False) ∧ (MMLnonT.nV = MMLnonT.nTypeName ↔ False) ∧
      (MMLnonT.nV = MMLnonT.nTypeList2 ↔ False) ∧ (MMLnonT.nV = MMLnonT.nTypeList1 ↔ False) ∧
      (MMLnonT.nV = MMLnonT.nTypeDec ↔ False) ∧ (MMLnonT.nV = MMLnonT.nTypeAbbrevDec ↔ False) ∧
      (MMLnonT.nV = MMLnonT.nType ↔ False) ∧ (MMLnonT.nV = MMLnonT.nTyVarList ↔ False) ∧
      (MMLnonT.nV = MMLnonT.nTyOp ↔ False) ∧ (MMLnonT.nV = MMLnonT.nTopLevelDecs ↔ False) ∧
      (MMLnonT.nV = MMLnonT.nTbaseList ↔ False) ∧ (MMLnonT.nV = MMLnonT.nTbase ↔ False) ∧
      (MMLnonT.nV = MMLnonT.nStructure ↔ False) ∧ (MMLnonT.nV = MMLnonT.nStructName ↔ False) ∧
      (MMLnonT.nV = MMLnonT.nSpecLineList ↔ False) ∧ (MMLnonT.nV = MMLnonT.nSpecLine ↔ False) ∧
      (MMLnonT.nV = MMLnonT.nSignatureValue ↔ False) ∧ (MMLnonT.nV = MMLnonT.nRelOps ↔ False) ∧
      (MMLnonT.nV = MMLnonT.nPtuple ↔ False) ∧ (MMLnonT.nV = MMLnonT.nPcons ↔ False) ∧
      (MMLnonT.nV = MMLnonT.nPbaseList1 ↔ False) ∧ (MMLnonT.nV = MMLnonT.nPbase ↔ False) ∧
      (MMLnonT.nV = MMLnonT.nPatternList ↔ False) ∧ (MMLnonT.nV = MMLnonT.nPattern ↔ False) ∧
      (MMLnonT.nV = MMLnonT.nPas ↔ False) ∧ (MMLnonT.nV = MMLnonT.nPapp ↔ False) ∧
      (MMLnonT.nV = MMLnonT.nPType ↔ False) ∧ (MMLnonT.nV = MMLnonT.nPTbase ↔ False) ∧
      (MMLnonT.nV = MMLnonT.nPEsfx ↔ False) ∧ (MMLnonT.nV = MMLnonT.nPEs ↔ False) ∧
      (MMLnonT.nV = MMLnonT.nPE ↔ False) ∧ (MMLnonT.nV = MMLnonT.nPConApp ↔ False) ∧
      (MMLnonT.nV = MMLnonT.nOptionalSignatureAscription ↔ False) ∧ (MMLnonT.nV = MMLnonT.nOptTypEqn ↔ False) ∧
      (MMLnonT.nV = MMLnonT.nOpID ↔ False) ∧ (MMLnonT.nV = MMLnonT.nNonETopLevelDecs ↔ False) ∧
      (MMLnonT.nV = MMLnonT.nMultOps ↔ False) ∧ (MMLnonT.nV = MMLnonT.nModPath ↔ False) ∧
      (MMLnonT.nV = MMLnonT.nListOps ↔ False) ∧ (MMLnonT.nV = MMLnonT.nLetDecs ↔ False) ∧
      (MMLnonT.nV = MMLnonT.nLetDec ↔ False) ∧ (MMLnonT.nV = MMLnonT.nFQV ↔ False) ∧
      (MMLnonT.nV = MMLnonT.nFDecl ↔ False) ∧ (MMLnonT.nV = MMLnonT.nEtyped ↔ False) ∧
      (MMLnonT.nV = MMLnonT.nEtuple ↔ False) ∧ (MMLnonT.nV = MMLnonT.nEseq ↔ False) ∧
      (MMLnonT.nV = MMLnonT.nErel ↔ False) ∧ (MMLnonT.nV = MMLnonT.nEmult ↔ False) ∧
      tail1 := by sorry

end gram
