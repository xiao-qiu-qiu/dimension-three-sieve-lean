import MomentLimitMarks
import PowerSum

namespace ThreeSieve
open Filter
open scoped Topology

variable {c : ℕ → Cloud} {B : ℝ}

private theorem Regular.moment_estimates (hc : Regular c B) : MomentEstimates c B where
  bound := hc.1
  power := hc.power
  sum_sqrt n _ hx := (c n).sum_sqrt hc.1 (hc.2.1 n) hx
  half_band := hc.half_band

theorem Regular.pair_limit (hc : Regular c B) (i j : ℕ) (hj : 0 < j) :
    Tendsto (fun n => (c n).pairs (fun u v => u^i * v^j)) atTop (𝓝 (pairMoment i j)) :=
  hc.moment_estimates.pair_limit i j hj

theorem Regular.triple_limit (hc : Regular c B) (i j l : ℕ) (hl : 0 < l) :
    Tendsto (fun n => (c n).triples (fun u v w => u^i * v^j * w^l)) atTop
      (𝓝 (tripleMoment i j l)) :=
  hc.moment_estimates.triple_limit i j l hl

end ThreeSieve
