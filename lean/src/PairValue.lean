import PairForm
import Mathlib.Analysis.Complex.ExponentialBounds

namespace ThreeSieve.Certificate
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

private theorem eval_pair1_0 :
    pair1_0 pairMoment = (253523306421/625000000000) + (123813707787/125000000000) * Real.log 2 := by
  norm_num [pair1_0, pairMoment, innerMoment, outerMoment, H, Finset.sum_range_succ, Nat.choose]
  ring

private theorem eval_pair2_0 :
    pair2_0 pairMoment = (4002895281/1250000000000) + (13272758037/4000000000000) * Real.log 2 := by
  norm_num [pair2_0, pairMoment, innerMoment, outerMoment, H, Finset.sum_range_succ, Nat.choose]
  ring

private theorem eval_pair3_0 :
    pair3_0 pairMoment = (2025001303392991/19440000000000000) + (-259361161031/3000000000000) * Real.log 2 := by
  norm_num [pair3_0, pairMoment, innerMoment, outerMoment, H, Finset.sum_range_succ, Nat.choose]
  ring

private theorem eval_pair4_0 :
    pair4_0 pairMoment = (20054293233032533/2177280000000000000) + (-299493597091/64000000000000) * Real.log 2 := by
  norm_num [pair4_0, pairMoment, innerMoment, outerMoment, H, Finset.sum_range_succ, Nat.choose]
  ring

private theorem eval_pair5_0 :
    pair5_0 pairMoment = (-483999739970449171/93312000000000000000) + (78139744143/80000000000000) * Real.log 2 := by
  norm_num [pair5_0, pairMoment, innerMoment, outerMoment, H, Finset.sum_range_succ, Nat.choose]
  ring

private theorem eval_pair6_0 :
    pair6_0 pairMoment = (2027701441123327/699840000000000000) + (51802919/3200000000000) * Real.log 2 := by
  norm_num [pair6_0, pairMoment, innerMoment, outerMoment, H, Finset.sum_range_succ, Nat.choose]
  ring

private theorem eval_pair7_0 :
    pair7_0 pairMoment = (-4566571865476364509/3734035200000000000000) + (123186808629/1568000000000000) * Real.log 2 := by
  norm_num [pair7_0, pairMoment, innerMoment, outerMoment, H, Finset.sum_range_succ, Nat.choose]
  ring

private theorem eval_pair8_0 :
    pair8_0 pairMoment = (4149638801690685047/18435465216000000000000) + (-5947654803/286720000000000) * Real.log 2 := by
  norm_num [pair8_0, pairMoment, innerMoment, outerMoment, H, Finset.sum_range_succ, Nat.choose]
  ring

private theorem eval_pair9_0 :
    pair9_0 pairMoment = (-805867813660270112749/34405002604707840000000000) + (14240327/11059200000000) * Real.log 2 := by
  norm_num [pair9_0, pairMoment, innerMoment, outerMoment, H, Finset.sum_range_succ, Nat.choose]
  ring

theorem pair_value : pairForm pairMoment = (390533729870551711855950249673/752609431977984000000000000000) + (6121762475116962481/6773760000000000000) * Real.log 2 := by
  rw [pairForm, eval_pair1_0, eval_pair2_0, eval_pair3_0, eval_pair4_0, eval_pair5_0, eval_pair6_0, eval_pair7_0, eval_pair8_0, eval_pair9_0]
  ring

end
end ThreeSieve.Certificate
