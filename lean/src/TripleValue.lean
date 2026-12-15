import TripleForm
import Mathlib.Analysis.Complex.ExponentialBounds

namespace ThreeSieve.Certificate
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

private theorem eval_triple1_0 :
    triple1_0 tripleMoment = (548335425771/3437500000000) + (371453030361/687500000000) * Real.log 2 := by
  norm_num [triple1_0, tripleMoment, innerMoment, outerMoment, H, Finset.sum_range_succ, Nat.choose]
  ring

private theorem eval_triple2_0 :
    triple2_0 tripleMoment = (24534492129/20000000000000) + (10859529303/4000000000000) * Real.log 2 := by
  norm_num [triple2_0, tripleMoment, innerMoment, outerMoment, H, Finset.sum_range_succ, Nat.choose]
  ring

private theorem eval_triple3_0 :
    triple3_0 tripleMoment = (-15419926945738781/427680000000000000) + (4739557504703/132000000000000) * Real.log 2 := by
  norm_num [triple3_0, tripleMoment, innerMoment, outerMoment, H, Finset.sum_range_succ, Nat.choose]
  ring

private theorem eval_triple4_0 :
    triple4_0 tripleMoment = (-12485377574720677/4354560000000000000) + (6321883701377/1408000000000000) * Real.log 2 := by
  norm_num [triple4_0, tripleMoment, innerMoment, outerMoment, H, Finset.sum_range_succ, Nat.choose]
  ring

private theorem eval_triple5_0 :
    triple5_0 tripleMoment = (52672016341253568881/35925120000000000000000) + (-10756454979767/4400000000000000) * Real.log 2 := by
  norm_num [triple5_0, tripleMoment, innerMoment, outerMoment, H, Finset.sum_range_succ, Nat.choose]
  ring

private theorem eval_triple5_1 :
    triple5_1 tripleMoment = (-2833654164481097/1995840000000000000) + 0 * Real.log 2 := by
  norm_num [triple5_1, tripleMoment, innerMoment, outerMoment, H, Finset.sum_range_succ, Nat.choose]

private theorem eval_triple6_0 :
    triple6_0 tripleMoment = (-315908907584592577/547430400000000000000) + (1270474348941/1408000000000000) * Real.log 2 := by
  norm_num [triple6_0, tripleMoment, innerMoment, outerMoment, H, Finset.sum_range_succ, Nat.choose]
  ring

private theorem eval_triple6_1 :
    triple6_1 tripleMoment = (38965337485858879/49268736000000000000) + 0 * Real.log 2 := by
  norm_num [triple6_1, tripleMoment, innerMoment, outerMoment, H, Finset.sum_range_succ, Nat.choose]

private theorem eval_triple6_2 :
    triple6_2 tripleMoment = (241893610049/237600000000000) + 0 * Real.log 2 := by
  norm_num [triple6_2, tripleMoment, innerMoment, outerMoment, H, Finset.sum_range_succ, Nat.choose]

private theorem eval_triple7_0 :
    triple7_0 tripleMoment = (4619907504248455197707/13800994099200000000000000) + (-1193447407537179/2414720000000000000) * Real.log 2 := by
  norm_num [triple7_0, tripleMoment, innerMoment, outerMoment, H, Finset.sum_range_succ, Nat.choose]
  ring

private theorem eval_triple7_1 :
    triple7_1 tripleMoment = (-883346172042674399/14370048000000000000000) + 0 * Real.log 2 := by
  norm_num [triple7_1, tripleMoment, innerMoment, outerMoment, H, Finset.sum_range_succ, Nat.choose]

private theorem eval_triple7_2 :
    triple7_2 tripleMoment = (-493626874189077751/1005903360000000000000) + 0 * Real.log 2 := by
  norm_num [triple7_2, tripleMoment, innerMoment, outerMoment, H, Finset.sum_range_succ, Nat.choose]

private theorem eval_triple8_0 :
    triple8_0 tripleMoment = (-12040736104150818397/140200574976000000000000) + (55311207116299/441548800000000000) * Real.log 2 := by
  norm_num [triple8_0, tripleMoment, innerMoment, outerMoment, H, Finset.sum_range_succ, Nat.choose]
  ring

private theorem eval_triple8_1 :
    triple8_1 tripleMoment = (9744623892135156671/1158800670720000000000000) + 0 * Real.log 2 := by
  norm_num [triple8_1, tripleMoment, innerMoment, outerMoment, H, Finset.sum_range_succ, Nat.choose]

private theorem eval_triple8_2 :
    triple8_2 tripleMoment = (7543840800342317/177367449600000000000) + 0 * Real.log 2 := by
  norm_num [triple8_2, tripleMoment, innerMoment, outerMoment, H, Finset.sum_range_succ, Nat.choose]

private theorem eval_triple9_0 :
    triple9_0 tripleMoment = (3492426721921276183109/412860031256494080000000000) + (-4384867249513/357654528000000000) * Real.log 2 := by
  norm_num [triple9_0, tripleMoment, innerMoment, outerMoment, H, Finset.sum_range_succ, Nat.choose]
  ring

private theorem eval_triple9_1 :
    triple9_1 tripleMoment = (-12793125940875752623/32705990130401280000000000) + 0 * Real.log 2 := by
  norm_num [triple9_1, tripleMoment, innerMoment, outerMoment, H, Finset.sum_range_succ, Nat.choose]

private theorem eval_triple9_2 :
    triple9_2 tripleMoment = (-1005075897985617893/417168241459200000000000) + 0 * Real.log 2 := by
  norm_num [triple9_2, tripleMoment, innerMoment, outerMoment, H, Finset.sum_range_succ, Nat.choose]

private theorem eval_triple9_3 :
    triple9_3 tripleMoment = (-18982167505714117/5363591675904000000000) + 0 * Real.log 2 := by
  norm_num [triple9_3, tripleMoment, innerMoment, outerMoment, H, Finset.sum_range_succ, Nat.choose]

theorem triple_value : tripleForm tripleMoment = (427150866509962236681857414939539/3477055575738286080000000000000000) + (18197357307970488362269/31294771200000000000000) * Real.log 2 := by
  rw [tripleForm, eval_triple1_0, eval_triple2_0, eval_triple3_0, eval_triple4_0, eval_triple5_0, eval_triple5_1, eval_triple6_0, eval_triple6_1, eval_triple6_2, eval_triple7_0, eval_triple7_1, eval_triple7_2, eval_triple8_0, eval_triple8_1, eval_triple8_2, eval_triple9_0, eval_triple9_1, eval_triple9_2, eval_triple9_3]
  ring

end
end ThreeSieve.Certificate
