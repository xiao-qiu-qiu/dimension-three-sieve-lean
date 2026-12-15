import PairForm
import LinearLimit

namespace ThreeSieve.Certificate
open Filter
open scoped Topology

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

variable {c : ℕ → Cloud} {B : ℝ}

private theorem mono (hc : Regular c B) (i j : ℕ) (hp : 0 < j) :
    LimitValue (fun n => (c n).pairs) (fun u v => u^i*v^j) (pairMoment i j) :=
  hc.pair_limit i j hp

private theorem limit_pair1_0 (hc : Regular c B) :
    LimitValue (fun n => (c n).pairs) (fun u v => pair1_0 (fun i j => u^i*v^j))
      (pair1_0 pairMoment) := by
  have hl := pair_linear c
  exact ((mono hc 0 1 (by decide)).scale hl (41271235929/31250000000))

private theorem limit_pair2_0 (hc : Regular c B) :
    LimitValue (fun n => (c n).pairs) (fun u v => pair2_0 (fun i j => u^i*v^j))
      (pair2_0 pairMoment) := by
  have hl := pair_linear c
  exact (((mono hc 0 2 (by decide)).scale hl (4424252679/250000000000)).add
      ((mono hc 1 1 (by decide)).scale hl (4424252679/250000000000)) hl)

private theorem limit_pair3_0 (hc : Regular c B) :
    LimitValue (fun n => (c n).pairs) (fun u v => pair3_0 (fun i j => u^i*v^j))
      (pair3_0 pairMoment) := by
  have hl := pair_linear c
  exact ((((mono hc 0 3 (by decide)).scale hl (-259361161031/187500000000)).add
      ((mono hc 1 2 (by decide)).scale hl (869260310513/250000000000)) hl).add
      ((mono hc 2 1 (by decide)).scale hl (-56061444537/250000000000)) hl)

private theorem limit_pair4_0 (hc : Regular c B) :
    LimitValue (fun n => (c n).pairs) (fun u v => pair4_0 (fun i j => u^i*v^j))
      (pair4_0 pairMoment) := by
  have hl := pair_linear c
  exact (((((mono hc 0 4 (by decide)).scale hl (-299493597091/1500000000000)).add
      ((mono hc 1 3 (by decide)).scale hl (284586517309/750000000000)) hl).add
      ((mono hc 2 2 (by decide)).scale hl (284586517309/500000000000)) hl).add
      ((mono hc 3 1 (by decide)).scale hl (-2484513297/250000000000)) hl)

private theorem limit_pair5_0 (hc : Regular c B) :
    LimitValue (fun n => (c n).pairs) (fun u v => pair5_0 (fun i j => u^i*v^j))
      (pair5_0 pairMoment) := by
  have hl := pair_linear c
  exact ((((((mono hc 0 5 (by decide)).scale hl (26046581381/250000000000)).add
      ((mono hc 1 4 (by decide)).scale hl (-17972828833/75000000000)) hl).add
      ((mono hc 2 3 (by decide)).scale hl (-17972828833/37500000000)) hl).add
      ((mono hc 3 2 (by decide)).scale hl (-17972828833/37500000000)) hl).add
      ((mono hc 4 1 (by decide)).scale hl (-1979815257/50000000000)) hl)

private theorem limit_pair6_0 (hc : Regular c B) :
    LimitValue (fun n => (c n).pairs) (fun u v => pair6_0 (fun i j => u^i*v^j))
      (pair6_0 pairMoment) := by
  have hl := pair_linear c
  exact (((((((mono hc 0 6 (by decide)).scale hl (51802919/12500000000)).add
      ((mono hc 1 5 (by decide)).scale hl (2716588749/25000000000)) hl).add
      ((mono hc 2 4 (by decide)).scale hl (2716588749/10000000000)) hl).add
      ((mono hc 3 3 (by decide)).scale hl (905529583/2500000000)) hl).add
      ((mono hc 4 2 (by decide)).scale hl (2716588749/10000000000)) hl).add
      ((mono hc 5 1 (by decide)).scale hl (478666251/6250000000)) hl)

private theorem limit_pair7_0 (hc : Regular c B) :
    LimitValue (fun n => (c n).pairs) (fun u v => pair7_0 (fun i j => u^i*v^j))
      (pair7_0 pairMoment) := by
  have hl := pair_linear c
  exact ((((((((mono hc 0 7 (by decide)).scale hl (41062269543/875000000000)).add
      ((mono hc 1 6 (by decide)).scale hl (-25216885707/250000000000)) hl).add
      ((mono hc 2 5 (by decide)).scale hl (-75650657121/250000000000)) hl).add
      ((mono hc 3 4 (by decide)).scale hl (-25216885707/50000000000)) hl).add
      ((mono hc 4 3 (by decide)).scale hl (-25216885707/50000000000)) hl).add
      ((mono hc 5 2 (by decide)).scale hl (-75650657121/250000000000)) hl).add
      ((mono hc 6 1 (by decide)).scale hl (-6279984207/250000000000)) hl)

private theorem limit_pair8_0 (hc : Regular c B) :
    LimitValue (fun n => (c n).pairs) (fun u v => pair8_0 (fun i j => u^i*v^j))
      (pair8_0 pairMoment) := by
  have hl := pair_linear c
  exact ((((((((mono hc 0 8 (by decide)).scale hl (-1982551601/70000000000)).add
      ((mono hc 1 7 (by decide)).scale hl (1982551601/52500000000)) hl).add
      ((mono hc 2 6 (by decide)).scale hl (1982551601/15000000000)) hl).add
      ((mono hc 3 5 (by decide)).scale hl (1982551601/7500000000)) hl).add
      ((mono hc 4 4 (by decide)).scale hl (1982551601/6000000000)) hl).add
      ((mono hc 5 3 (by decide)).scale hl (1982551601/7500000000)) hl).add
      ((mono hc 6 2 (by decide)).scale hl (1982551601/15000000000)) hl)

private theorem limit_pair9_0 (hc : Regular c B) :
    LimitValue (fun n => (c n).pairs) (fun u v => pair9_0 (fun i j => u^i*v^j))
      (pair9_0 pairMoment) := by
  have hl := pair_linear c
  exact (((((((((mono hc 0 9 (by decide)).scale hl (14240327/3600000000)).add
      ((mono hc 1 8 (by decide)).scale hl (-14240327/2800000000)) hl).add
      ((mono hc 2 7 (by decide)).scale hl (-14240327/700000000)) hl).add
      ((mono hc 3 6 (by decide)).scale hl (-14240327/300000000)) hl).add
      ((mono hc 4 5 (by decide)).scale hl (-14240327/200000000)) hl).add
      ((mono hc 5 4 (by decide)).scale hl (-14240327/200000000)) hl).add
      ((mono hc 6 3 (by decide)).scale hl (-14240327/300000000)) hl).add
      ((mono hc 7 2 (by decide)).scale hl (-14240327/700000000)) hl)

theorem pair_limit (hc : Regular c B) :
    Tendsto (fun n => (c n).pairs pairPoly) atTop (𝓝 (pairForm pairMoment)) := by
  have hl := pair_linear c
  have he : pairPoly = fun u v => pairForm (fun i j => u^i*v^j) := by
    funext u v
    exact pair_identity u v
  rw [he]
  exact (((((((((limit_pair1_0 hc).add
      (limit_pair2_0 hc) hl).add
      (limit_pair3_0 hc) hl).add
      (limit_pair4_0 hc) hl).add
      (limit_pair5_0 hc) hl).add
      (limit_pair6_0 hc) hl).add
      (limit_pair7_0 hc) hl).add
      (limit_pair8_0 hc) hl).add
      (limit_pair9_0 hc) hl)

end ThreeSieve.Certificate
