import CakeML.Compiler.Parsing.Proofs.PegComplete

noncomputable section
namespace Aux.M3PartD
open HOL tokens gram peg cmlPEG grammar location pegComplete gramProps mlstring tokenUtils NTproperties
set_option linter.unusedSimpArgs false
local macro "child_decreases " word:Lean.Parser.Tactic.rwRule : tactic => `(tactic|
  (rw [$word]
   first
   | exact Or.inr ⟨rfl,by decide⟩
   | apply Or.inl; simp only [List.length_append]; omega
   | simp only [List.length_append,RANK,mkNT,NT_rank]; omega))

local macro "grammar_boundary" : tactic => `(tactic|
  first
  | solve | trivial | simp [stoppers,UNIV,DELETE,DIFF,UNION,LIST_TO_SET,INSERT,EMPTY,nestoppers] <;> grind only
  | solve
    | simp [stoppers,UNIV,DELETE,DIFF,UNION,LIST_TO_SET,INSERT,EMPTY,nestoppers,
      starts_nTyvarN,
      starts_nStructName,
      starts_nUQTyOp,
      starts_nTyOp,
      starts_nPTbase,
      starts_nTbaseList,
      starts_nTyVarList,
      starts_nModPath,
      starts_nLetDec,
      starts_nLetDecs,
      starts_nTypeDec,
      starts_nTypeAbbrevDec,
      starts_nStructure,
      starts_nDecl,
      starts_nDecls,
      starts_nMultOps,
      starts_nRelOps,
      starts_nAddOps,
      starts_nCompOps,
      starts_nListOps,
      starts_nSpecLine,
      starts_nSpecLineList,
      starts_nV,
      starts_nFQV,
      starts_nUQConstructorName,
      starts_nConstructorName,
      starts_nEtuple,
      starts_nEliteral,
      starts_nEbase,
      starts_nEapp,
      starts_nEmult,
      starts_nEadd,
      starts_nElistop,
      starts_nErel,
      starts_nEcomp,
      starts_nEbefore,
      starts_nEtyped,
      starts_nElogicAND,
      starts_nElogicOR,
      starts_nEhandle,
      starts_nE,
      starts_nTopLevelDecs,
      starts_nNonETopLevelDecs,
      starts_nEseq,
      starts_nElist1,
      starts_nElist2,
      starts_nPtuple,
      starts_nPbase,
      starts_nPConApp,
      starts_nPapp,
      starts_nPcons,
      starts_nPas,
      starts_nPattern,
      starts_nPatternList,
      starts_nPbaseList1,
      starts_nPEsfx,
      starts_nTbase,
      starts_nDType,cons_not_prefix,first_nil,isInt,isString,isCharT,isWordT,isTyvarT,isAlphaSym,IS_SOME,destFFIT]
      <;> grind only [validSym_incompatibility])

local macro "grammar_nonnullable" : tactic => `(tactic|
  (apply nonnullable_of_missing EndT; grammar_boundary))



theorem tuple_one_on_constructor {i j r o} (ctor : Runs (pnt nConstructorName) i (Success j r o)) :
    Parsed (pnt nPbase) i j (bindNT nPbase r) := by
  have miss : Failed (pnt nV) i := by
    apply fails_outside NTS_in_PEG_exprs.1 nonnullable_nV
    rintro t loc tl rfl v
    obtain ⟨pt,_,head,valid,fr⟩ := pegSound.peg_sound _ _ _ _ _ ctor
    have len := pegSound.rfringe_length_not_nullable _ _ nonnullable_nConstructorName pt head valid
    cases he : real_fringe pt with
    | nil => simp [he,LENGTH] at len
    | cons hd xs =>
      rw [he] at fr
      rw [← (List.cons.inj fr).1] at he
      have st := fringe_first cmlG pt t loc xs ⟨he,valid⟩
      rw [head] at st
      exact cmlNTProps.firstSets_nV_nConstructorName t ⟨st,v⟩
  obtain ⟨l,e,h⟩ := miss
  exact ⟨_,rule_nPbase.mpr (.seq_success (.choice_success2 h (.choice_success1 ctor)) .empty)⟩

theorem step_nPapp : UnderInduction nPapp := by
  intro c ih sf stop
  obtain ⟨cs,tree,r,hr,parts⟩ := child_production c
  rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hr
  change r ∈ [_,_] at hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  have ends : headOK (fun t => ¬ firstSet cmlG [NN nPbase] t) sf :=
    headOK_weaken stop (by grammar_boundary)
  rcases hr with rfl | rfl
  · obtain ⟨a,b,rfl,word⟩ := parts.parts2
    have pa := List.length_pos_iff.mpr (a.word_nonempty nonnullable_nPConApp)
    have pb := List.length_pos_iff.mpr (b.word_nonempty nonnullable_nPbase)
    have endBase := ih b (by child_decreases word) sf (fun _ _ _ _ => True.intro)
    have pre (xs : Input) : isPREFIX xs xs := by induction xs <;> simp_all [isPREFIX]
    obtain ⟨ctor,i,args,eo,err,hc,ha,fold⟩ := papp_complete (master := a.word)
      ⟨fun pt w n tail ⟨lt,v,_,hd,f,s⟩ => ih (m := n) ⟨pt,w,v,hd,f⟩
        (Or.inl (by change w.length < c.word.length; rw [word,List.length_append]; change w.length < a.word.length at lt; omega)) tail
        (by rintro t l tl rfl; exact s (by simp)),
       fun pt tail ⟨v,hd,f⟩ => complete_nConstructorName ⟨pt,a.word,v,hd,f⟩ tail⟩
      a.word a.tree [] ⟨pre _,a.valid,a.head,a.fringe,by simp⟩
    obtain ⟨ob,hb⟩ := endBase
    obtain ⟨err',ha'⟩ := extend_Pbase_list args i (b.word ++ sf) sf [b.tree] err ob
      ⟨ha,hb,by cases sf with
               | nil => simp
               | cons x xs => exact fun _ => ends x.1 x.2 xs rfl⟩
    simp only [List.append_nil] at hc
    have ctorRun := nConstructorName_input_monotone (sfx := b.word ++ sf) hc
    have action (xs : List mlptree) :
        ptPapply (ctor :: (xs ++ [b.tree])) =
          [bindNT0 nPapp [FOLDL (fun p q => bindNT0 nPConApp [p,q]) (bindNT0 nPConApp [ctor]) xs,b.tree]] := by
      have h := ptPapply0_FOLDL xs (bindNT0 nPConApp [ctor]) b.tree
      cases xs <;> exact h
    rw [tree,word]
    simp only [ParsesTree,List.append_assoc,rule_nPapp]
    apply choose_first
    refine ⟨_,seq2_ok.mpr ⟨_,_,_,_,_,ctorRun,.rpt ha',?_,rfl⟩⟩
    have flat_more (xs : List (List mlptree)) : FLAT (xs ++ [[b.tree]]) = FLAT xs ++ [b.tree] := by
      induction xs with
      | nil => rfl
      | cons x xs it => simp [FLAT,it,List.append_assoc]
    rw [flat_more,fold]
    have he := action (FLAT args)
    cases hx : FLAT args <;> simp [hx,LENGTH] at he ⊢ <;> exact he.symm
  · obtain ⟨a,rfl,word⟩ := parts.parts1
    have base := ih a (Or.inr ⟨congrArg List.length word.symm,by decide⟩) sf (fun _ _ _ _ => True.intro)
    rw [tree,word]
    simp only [ParsesTree,rule_nPapp]
    obtain ⟨res,hc⟩ := eval_total _ PEG_wellformed _ NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (a.word ++ sf)
    cases res with
    | Failure l e => exact choose_later (sequence_miss ⟨l,e,hc⟩) (choose_first (map_one base))
    | Success j v o =>
      obtain ⟨ctor,rfl,_,_,_⟩ := pegSound.peg_sound _ _ _ _ _ hc
      obtain ⟨op,hp⟩ := tuple_one_on_constructor hc
      obtain ⟨ob,hb⟩ := base
      have same := peg_unique hp _ hb
      obtain ⟨hj,ht,_⟩ := pegresult.Success.inj same
      subst j
      have treeEq : bindNT0 nPbase [ctor] = a.tree := (List.cons.inj ht).1.symm
      obtain ⟨fl,fe,bad⟩ := fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 nonnullable_nPbase sf ends
      apply choose_first
      exact ⟨_,seq2_ok.mpr ⟨_,_,_,_,_,hc,.rpt (.nil bad),by rw [← treeEq]; rfl,rfl⟩⟩


theorem ebase_after_lparen {v sf rest} (lp : Constituent (TK LparT)) (a : Constituent (NN nE))
    (run : Parsed peg_EbaseParen (lp.word ++ (a.word ++ rest)) sf v) :
    Parsed (pnt nEbase) (lp.word ++ (a.word ++ rest)) sf v := by
  apply eval_node FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.1
    cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  apply choose_later
  · exact map_miss (fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.1 nonnullable_nEliteral _
      (headOK_terminal lp _ (by grammar_boundary)))
  apply choose_later
  · exact sequence_miss_after (terminal_parse lp _) (token_miss_on
      (headOK_of_constituent a (by intro t h eq; subst t; revert h; grammar_boundary) (fun hn => False.elim (a.word_nonempty nonnullable_nE hn))))
  exact choose_first run

theorem ebase_sequence (c : Constituent (NN nEbase)) (ih : Earlier nEbase c.word) (sf : Input)
    (lp : Constituent (TK LparT)) (es : Constituent (NN nEseq)) (rp : Constituent (TK RparT))
    (word : c.word = lp.word ++ es.word ++ rp.word) (tree : c.tree = bindNT0 nEbase [lp.tree,es.tree,rp.tree]) :
    ParsesTree nEbase c.tree c.word sf := by
  obtain ⟨cs,ts,r,hr,parts⟩ := child_production es
  rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hr
  change r ∈ [_,_] at hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  have pos := terminal_pos lp
  rcases hr with rfl | rfl
  · obtain ⟨a,k,b,rfl,ws⟩ := parts.parts3
    rw [ws] at word
    have ra := ih a (by child_decreases word) (k.word ++ (b.word ++ (rp.word ++ sf)))
      (headOK_terminal k _ (by grammar_boundary))
    have rb := ih b (by child_decreases word) (rp.word ++ sf) (headOK_terminal rp _ (by grammar_boundary))
    have finish := choose_later (token_miss_on (t := RparT) (headOK_terminal k _ (by grammar_boundary)))
      (choose_later (sequence_miss (es := [pnt nElist1,tokeq RparT]) (f := I)
        (token_miss_on (t := CommaT) (headOK_terminal k _ (by grammar_boundary))))
        (choose_first (es := []) (sequence_head (f := I) (terminal_parse k _)
          (sequence_head rb (sequence_head (terminal_parse rp sf) sequence_end)))))
    rw [tree,ts,word]
    simp only [ParsesTree,List.append_assoc]
    apply ebase_after_lparen lp a
    have run := sequence_head (f := peg_EbaseParenFn) (terminal_parse lp _)
      (sequence_head ra (sequence_head finish sequence_end))
    obtain ⟨l,wk,tk⟩ := k.terminal
    simpa [tk,peg_EbaseParenFn,mktokLf,tokenUtils.destLf,tokenUtils.destTOK,TK,I] using run
  · obtain ⟨a,rfl,ws⟩ := parts.parts1
    rw [ws] at word
    have ra := ih a (by child_decreases word) (rp.word ++ sf) (headOK_terminal rp _ (by grammar_boundary))
    rw [tree,ts,word]
    simp only [ParsesTree,List.append_assoc]
    apply ebase_after_lparen lp a
    exact sequence_head (terminal_parse lp _) (sequence_head ra (sequence_head (choose_first (terminal_parse rp sf)) sequence_end))

theorem ebase_tuple (c : Constituent (NN nEbase)) (ih : Earlier nEbase c.word) (sf : Input)
    (tuple : Constituent (NN nEtuple)) (word : c.word = tuple.word) (tree : c.tree = bindNT0 nEbase [tuple.tree]) :
    ParsesTree nEbase c.tree c.word sf := by
  obtain ⟨cs,tt,r,hr,parts⟩ := child_production tuple
  rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hr
  obtain rfl : r = [TK LparT,NN nElist2,TK RparT] := by simpa [LIST_TO_SET] using hr
  obtain ⟨lp,ls,rp,rfl,wt⟩ := parts.parts3
  obtain ⟨cs,ts,r,hr,parts⟩ := child_production ls
  rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hr
  obtain rfl : r = [NN nE,TK CommaT,NN nElist1] := by simpa [LIST_TO_SET] using hr
  obtain ⟨a,k,b,rfl,ws⟩ := parts.parts3
  rw [wt,ws] at word
  have pos := terminal_pos lp
  have ra := ih a (by child_decreases word) (k.word ++ (b.word ++ (rp.word ++ sf))) (headOK_terminal k _ (by grammar_boundary))
  have rb := ih b (by child_decreases word) (rp.word ++ sf) (headOK_terminal rp _ (by grammar_boundary))
  rw [tree,tt,ts,word]
  simp only [ParsesTree,List.append_assoc]
  apply ebase_after_lparen lp a
  have finish := choose_later (token_miss_on (t := RparT) (headOK_terminal k _ (by grammar_boundary)))
    (choose_first (es := [seql [tokeq SemicolonT,pnt nEseq,tokeq RparT] I])
      (sequence_head (f := I) (terminal_parse k _) (sequence_head rb (sequence_head (terminal_parse rp sf) sequence_end))))
  have run := sequence_head (f := peg_EbaseParenFn) (terminal_parse lp _)
    (sequence_head ra (sequence_head finish sequence_end))
  obtain ⟨l,wk,tk⟩ := k.terminal
  simpa [tk,peg_EbaseParenFn,tokenUtils.destLf,tokenUtils.destTOK,TK,I] using run

theorem step_nEbase : UnderInduction nEbase := by
  intro c ih sf stop
  obtain ⟨cs,tree,r,hr,parts⟩ := child_production c
  rw [cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hr
  simp only [UNION,INSERT,LIST_TO_SET,List.mem_cons,List.not_mem_nil,or_false,and_true] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨lp,a,rp,rfl,word⟩ := parts.parts3
    exact ebase_sequence c ih sf lp a rp word tree
  · obtain ⟨t,rfl,word⟩ := parts.parts1
    exact ebase_tuple c ih sf t word tree
  · obtain ⟨a1,a2,rfl,word⟩ := parts.parts2
    rw [tree,word]
    simp only [ParsesTree,List.append_assoc,List.nil_append]
    apply eval_node FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.1
      cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact (choose_later (map_miss (fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.1 (by grammar_nonnullable) _ (headOK_terminal a1 _ (by grammar_boundary)))) (choose_first (sequence_head (terminal_parse a1 _) (sequence_head (terminal_parse a2 _) sequence_end))))
  · obtain ⟨a1,rfl,word⟩ := parts.parts1
    have run0 := complete_nFQV a1 sf
    rw [tree,word]
    simp only [ParsesTree,List.append_assoc,List.nil_append]
    apply eval_node FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.1
      cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact (choose_later (map_miss (fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.1 (by grammar_nonnullable) _ (headOK_of_constituent a1 (by grammar_boundary) (fun hn => False.elim (a1.word_nonempty (by grammar_nonnullable) hn))))) (choose_later (sequence_miss (token_miss_on (headOK_of_constituent a1 (by grammar_boundary) (fun hn => False.elim (a1.word_nonempty (by grammar_nonnullable) hn))))) (choose_later (sequence_miss (token_miss_on (headOK_of_constituent a1 (by grammar_boundary) (fun hn => False.elim (a1.word_nonempty (by grammar_nonnullable) hn))))) (choose_later (sequence_miss (token_miss_on (headOK_of_constituent a1 (by grammar_boundary) (fun hn => False.elim (a1.word_nonempty (by grammar_nonnullable) hn))))) (choose_later (sequence_miss (token_miss_on (headOK_of_constituent a1 (by grammar_boundary) (fun hn => False.elim (a1.word_nonempty (by grammar_nonnullable) hn))))) (choose_first (map_one run0)))))))
  · obtain ⟨a1,rfl,word⟩ := parts.parts1
    have run0 := complete_nConstructorName a1 sf
    rw [tree,word]
    simp only [ParsesTree,List.append_assoc,List.nil_append]
    apply eval_node FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.1
      cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact (choose_later (map_miss (fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.1 (by grammar_nonnullable) _ (headOK_of_constituent a1 (by grammar_boundary) (fun hn => False.elim (a1.word_nonempty (by grammar_nonnullable) hn))))) (choose_later (sequence_miss (token_miss_on (headOK_of_constituent a1 (by grammar_boundary) (fun hn => False.elim (a1.word_nonempty (by grammar_nonnullable) hn))))) (choose_later (sequence_miss (token_miss_on (headOK_of_constituent a1 (by grammar_boundary) (fun hn => False.elim (a1.word_nonempty (by grammar_nonnullable) hn))))) (choose_later (sequence_miss (token_miss_on (headOK_of_constituent a1 (by grammar_boundary) (fun hn => False.elim (a1.word_nonempty (by grammar_nonnullable) hn))))) (choose_later (sequence_miss (token_miss_on (headOK_of_constituent a1 (by grammar_boundary) (fun hn => False.elim (a1.word_nonempty (by grammar_nonnullable) hn))))) (choose_later (map_miss (fails_outside NTS_in_PEG_exprs.2.2.1 (by grammar_nonnullable) _ (headOK_of_constituent a1 (by grammar_boundary) (fun hn => False.elim (a1.word_nonempty (by grammar_nonnullable) hn))))) (choose_first (map_one run0))))))))
  · obtain ⟨a1,rfl,word⟩ := parts.parts1
    have run0 := complete_nEliteral (sf := sf) a1.valid a1.head a1.fringe
    rw [tree,word]
    simp only [ParsesTree,List.append_assoc,List.nil_append]
    apply eval_node FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.1
      cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact (choose_first (map_one run0))
  · obtain ⟨a1,a2,a3,a4,a5,rfl,word⟩ := parts.parts5
    have pos0 := terminal_pos a1
    have pos2 := terminal_pos a3
    have pos4 := terminal_pos a5
    have run1 := ih (m := nLetDecs) a2 (by child_decreases word) (a3.word ++ (a4.word ++ (a5.word ++ sf))) (headOK_terminal a3 _ (by grammar_boundary))
    have run3 := ih (m := nEseq) a4 (by child_decreases word) (a5.word ++ sf) (headOK_terminal a5 _ (by grammar_boundary))
    rw [tree,word]
    simp only [ParsesTree,List.append_assoc,List.nil_append]
    apply eval_node FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.1
      cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact (choose_later (map_miss (fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.1 (by grammar_nonnullable) _ (headOK_terminal a1 _ (by grammar_boundary)))) (choose_later (sequence_miss (token_miss_on (headOK_terminal a1 _ (by grammar_boundary)))) (choose_later (sequence_miss (token_miss_on (headOK_terminal a1 _ (by grammar_boundary)))) (choose_later (sequence_miss (token_miss_on (headOK_terminal a1 _ (by grammar_boundary)))) (choose_first (sequence_head (terminal_parse a1 _) (sequence_head run1 (sequence_head (terminal_parse a3 _) (sequence_head run3 (sequence_head (terminal_parse a5 _) sequence_end))))))))))
  · obtain ⟨a1,a2,rfl,word⟩ := parts.parts2
    rw [tree,word]
    simp only [ParsesTree,List.append_assoc,List.nil_append]
    apply eval_node FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.1
      cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact (choose_later (map_miss (fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.1 (by grammar_nonnullable) _ (headOK_terminal a1 _ (by grammar_boundary)))) (choose_later (sequence_miss (token_miss_on (headOK_terminal a1 _ (by grammar_boundary)))) (choose_later (sequence_miss (token_miss_on (headOK_terminal a1 _ (by grammar_boundary)))) (choose_first (sequence_head (terminal_parse a1 _) (sequence_head (skip_optional (fails_outside NTS_in_PEG_exprs.2.2.2.2.1 (by grammar_nonnullable) _ (headOK_terminal a2 _ (by grammar_boundary)))) (sequence_head (terminal_parse a2 _) sequence_end)))))))
  · obtain ⟨a1,a2,a3,rfl,word⟩ := parts.parts3
    have pos0 := terminal_pos a1
    have pos2 := terminal_pos a3
    have run1 := ih (m := nElist1) a2 (by child_decreases word) (a3.word ++ sf) (headOK_terminal a3 _ (by grammar_boundary))
    rw [tree,word]
    simp only [ParsesTree,List.append_assoc,List.nil_append]
    apply eval_node FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.1
      cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact (choose_later (map_miss (fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.1 (by grammar_nonnullable) _ (headOK_terminal a1 _ (by grammar_boundary)))) (choose_later (sequence_miss (token_miss_on (headOK_terminal a1 _ (by grammar_boundary)))) (choose_later (sequence_miss (token_miss_on (headOK_terminal a1 _ (by grammar_boundary)))) (choose_first (sequence_head (terminal_parse a1 _) (sequence_head (take_optional run1) (sequence_head (terminal_parse a3 _) sequence_end)))))))
  · obtain ⟨a1,a2,rfl,word⟩ := parts.parts2
    have pos0 := terminal_pos a1
    have run1 := complete_nOpID (sf := sf) a2.valid a2.head a2.fringe
    rw [tree,word]
    simp only [ParsesTree,List.append_assoc,List.nil_append]
    apply eval_node FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.1
      cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact (choose_later (map_miss (fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.1 (by grammar_nonnullable) _ (headOK_terminal a1 _ (by grammar_boundary)))) (choose_later (sequence_miss (token_miss_on (headOK_terminal a1 _ (by grammar_boundary)))) (choose_later (sequence_miss (token_miss_on (headOK_terminal a1 _ (by grammar_boundary)))) (choose_later (sequence_miss (token_miss_on (headOK_terminal a1 _ (by grammar_boundary)))) (choose_later (sequence_miss (token_miss_on (headOK_terminal a1 _ (by grammar_boundary)))) (choose_later (map_miss (fails_outside NTS_in_PEG_exprs.2.2.1 (by grammar_nonnullable) _ (headOK_terminal a1 _ (by grammar_boundary)))) (choose_later (map_miss (fails_outside NTS_in_PEG_exprs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by grammar_nonnullable) _ (headOK_terminal a1 _ (by grammar_boundary)))) (choose_first (sequence_head (terminal_parse a1 _) (sequence_head run1 sequence_end))))))))))

end Aux.M3PartD
