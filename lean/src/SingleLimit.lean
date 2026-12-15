import SingleForm
import LinearLimit

namespace ThreeSieve.Certificate
open Filter
open scoped Topology

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

variable {c : ℕ → Cloud} {B : ℝ}

private theorem mono (hc : Regular c B) (i : ℕ) (hp : 0 < i) :
    LimitValue (fun n => (c n).sumTo 1) (fun u => u^i) (singleMoment i) :=
  power_one hc i hp

private theorem limit_single1_0 (hc : Regular c B) :
    LimitValue (fun n => (c n).sumTo 1) (fun u => single1_0 (fun i => u^i))
      (single1_0 singleMoment) := by
  have hl := single_linear c
  exact ((mono hc 1 (by decide)).scale hl (41283208929/62500000000))

private theorem limit_single2_0 (hc : Regular c B) :
    LimitValue (fun n => (c n).sumTo 1) (fun u => single2_0 (fun i => u^i))
      (single2_0 singleMoment) := by
  have hl := single_linear c
  exact ((mono hc 2 (by decide)).scale hl (790555632279/500000000000))

private theorem limit_single3_0 (hc : Regular c B) :
    LimitValue (fun n => (c n).sumTo 1) (fun u => single3_0 (fun i => u^i))
      (single3_0 singleMoment) := by
  have hl := single_linear c
  exact ((mono hc 3 (by decide)).scale hl (-1906734954637/750000000000))

private theorem limit_single4_0 (hc : Regular c B) :
    LimitValue (fun n => (c n).sumTo 1) (fun u => single4_0 (fun i => u^i))
      (single4_0 singleMoment) := by
  have hl := single_linear c
  exact ((mono hc 4 (by decide)).scale hl (-294524570497/1000000000000))

private theorem limit_single5_0 (hc : Regular c B) :
    LimitValue (fun n => (c n).sumTo 1) (fun u => single5_0 (fun i => u^i))
      (single5_0 singleMoment) := by
  have hl := single_linear c
  exact ((mono hc 5 (by decide)).scale hl (114085401809/750000000000))

private theorem limit_single6_0 (hc : Regular c B) :
    LimitValue (fun n => (c n).sumTo 1) (fun u => single6_0 (fun i => u^i))
      (single6_0 singleMoment) := by
  have hl := single_linear c
  exact ((mono hc 6 (by decide)).scale hl (-698317907/50000000000))

private theorem limit_single7_0 (hc : Regular c B) :
    LimitValue (fun n => (c n).sumTo 1) (fun u => single7_0 (fun i => u^i))
      (single7_0 singleMoment) := by
  have hl := single_linear c
  exact ((mono hc 7 (by decide)).scale hl (107341424793/1750000000000))

private theorem limit_single8_0 (hc : Regular c B) :
    LimitValue (fun n => (c n).sumTo 1) (fun u => single8_0 (fun i => u^i))
      (single8_0 singleMoment) := by
  have hl := single_linear c
  exact ((mono hc 8 (by decide)).scale hl (-1982551601/60000000000))

private theorem limit_single9_0 (hc : Regular c B) :
    LimitValue (fun n => (c n).sumTo 1) (fun u => single9_0 (fun i => u^i))
      (single9_0 singleMoment) := by
  have hl := single_linear c
  exact ((mono hc 9 (by decide)).scale hl (14240327/3150000000))

theorem single_limit (hc : Regular c B) :
    Tendsto (fun n => (c n).sumTo 1 singleInt) atTop (𝓝 (singleForm singleMoment)) := by
  have hl := single_linear c
  have he : singleInt = fun u => singleForm (fun i => u^i) := by
    funext u
    exact single_identity u
  rw [he]
  exact (((((((((limit_single1_0 hc).add
      (limit_single2_0 hc) hl).add
      (limit_single3_0 hc) hl).add
      (limit_single4_0 hc) hl).add
      (limit_single5_0 hc) hl).add
      (limit_single6_0 hc) hl).add
      (limit_single7_0 hc) hl).add
      (limit_single8_0 hc) hl).add
      (limit_single9_0 hc) hl)

end ThreeSieve.Certificate
