import SingleForm
import Mathlib.Analysis.Complex.ExponentialBounds

namespace ThreeSieve.Certificate
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

private theorem eval_single1_0 :
    single1_0 singleMoment = (123849626787/62500000000) + 0 * Real.log 2 := by
  norm_num [single1_0, singleMoment]

private theorem eval_single2_0 :
    single2_0 singleMoment = (2371666896837/1000000000000) + 0 * Real.log 2 := by
  norm_num [single2_0, singleMoment]

private theorem eval_single3_0 :
    single3_0 singleMoment = (-1906734954637/750000000000) + 0 * Real.log 2 := by
  norm_num [single3_0, singleMoment]

private theorem eval_single4_0 :
    single4_0 singleMoment = (-883573711491/4000000000000) + 0 * Real.log 2 := by
  norm_num [single4_0, singleMoment]

private theorem eval_single5_0 :
    single5_0 singleMoment = (114085401809/1250000000000) + 0 * Real.log 2 := by
  norm_num [single5_0, singleMoment]

private theorem eval_single6_0 :
    single6_0 singleMoment = (-698317907/100000000000) + 0 * Real.log 2 := by
  norm_num [single6_0, singleMoment]

private theorem eval_single7_0 :
    single7_0 singleMoment = (322024274379/12250000000000) + 0 * Real.log 2 := by
  norm_num [single7_0, singleMoment]

private theorem eval_single8_0 :
    single8_0 singleMoment = (-1982551601/160000000000) + 0 * Real.log 2 := by
  norm_num [single8_0, singleMoment]

private theorem eval_single9_0 :
    single9_0 singleMoment = (14240327/9450000000) + 0 * Real.log 2 := by
  norm_num [single9_0, singleMoment]

theorem single_value : singleForm singleMoment = (1397206266571531/826875000000000) + 0 * Real.log 2 := by
  rw [singleForm, eval_single1_0, eval_single2_0, eval_single3_0, eval_single4_0, eval_single5_0, eval_single6_0, eval_single7_0, eval_single8_0, eval_single9_0]
  ring

end
end ThreeSieve.Certificate
