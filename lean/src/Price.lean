import SingleValue
import PairValue
import TripleValue

namespace ThreeSieve.Certificate

/-- The constant term uses the full long-range error allowance. The last
subtraction bounds the overlap of the two shifted second differences. -/
theorem positive :
    (21:ℝ)/10000 < 110298/100000 - singleForm singleMoment + pairForm pairMoment -
      tripleForm tripleMoment - (1323/1000)*(23/1000) := by
  rw [single_value, pair_value, triple_value]
  linarith only [Real.log_two_gt_d9, Real.log_two_lt_d9]

end ThreeSieve.Certificate
