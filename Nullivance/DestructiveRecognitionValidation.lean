import Nullivance.RecognitionDestructiveAlpha

open Nullivance.Recognition.Destructive
open Nullivance.Recognition.Destructive.Alpha

#check branch_iff
#print axioms branch_iff
#check win_iff
#print axioms win_iff
#check lose_iff
#print axioms lose_iff
#check loss_feasible
#print axioms loss_feasible
#check honest
#print axioms honest
#check incompatible
#print axioms incompatible
#check Alpha.signal_eq
#print axioms Alpha.signal_eq
#check Alpha.scalarQ
#print axioms Alpha.scalarQ
#check Alpha.strategy_wins
#print axioms Alpha.strategy_wins
#check Alpha.pair_split
#print axioms Alpha.pair_split
#check Alpha.exact_allowed
#print axioms Alpha.exact_allowed
#check Alpha.tag_split
#print axioms Alpha.tag_split
#check Alpha.required
#print axioms Alpha.required
#check Alpha.leaf_false
#print axioms Alpha.leaf_false
#check Alpha.fixed_requires
#print axioms Alpha.fixed_requires
#check Alpha.adaptive_requires
#print axioms Alpha.adaptive_requires
#check Alpha.witnesses
#print axioms Alpha.witnesses
#check Alpha.no_fixed
#print axioms Alpha.no_fixed
#check Alpha.budget_necessary
#print axioms Alpha.budget_necessary
#check Alpha.gap_necessary
#print axioms Alpha.gap_necessary
#check Alpha.exact_budget
#print axioms Alpha.exact_budget
#check Alpha.blocked
#print axioms Alpha.blocked
#check Alpha.unrestricted
#print axioms Alpha.unrestricted
#check Alpha.finish_ok
#print axioms Alpha.finish_ok
#check Alpha.reduce_ok
#print axioms Alpha.reduce_ok
#check Alpha.compress_safe
#print axioms Alpha.compress_safe
#check Alpha.separator_iff
#print axioms Alpha.separator_iff
#check Alpha.rational_correct
#print axioms Alpha.rational_correct
#check Alpha.check_invalid
#print axioms Alpha.check_invalid
#check Alpha.check_exact
#print axioms Alpha.check_exact

-- Exact rational controls. The measured tag and payload, not the hidden
-- state, are the only data visible to choose and answer.
example : check 0 (1/4) 0 = some false := by norm_num [check]
example : check 1 (1/4) 0 = some false := by norm_num [check]
example : check 2 (1/4) (1/10) = some true := by norm_num [check]
example : check 200 (1/4) (1/8) = some false := by norm_num [check]
example : check 2 (1/2) (1/5) = some true := by norm_num [check]
example : check 2 0 0 = none := by norm_num [check]
example : check 2 (3/4) 0 = none := by norm_num [check]
example : check 2 (1/4) (-1/10) = none := by norm_num [check]
example : choose (1/4) = Test.power := by norm_num [choose]
example : choose (3/4) = Test.shape := by norm_num [choose]
example : answer (1/4) (1/4) (1/10) = true := by norm_num [answer, abs_eq_max_neg]
example : answer (1/4) (1/4) (3/20) = false := by norm_num [answer, abs_eq_max_neg]
example : answer (1/4) (3/4) (7/20) = true := by norm_num [answer, abs_eq_max_neg]
example : answer (1/4) (3/4) (3/5) = false := by norm_num [answer, abs_eq_max_neg]
