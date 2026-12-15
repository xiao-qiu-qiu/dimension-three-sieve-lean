import TripleForm
import LinearLimit

namespace ThreeSieve.Certificate
open Filter
open scoped Topology

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

variable {c : ℕ → Cloud} {B : ℝ}

private theorem mono (hc : Regular c B) (i j k : ℕ) (hp : 0 < k) :
    LimitValue (fun n => (c n).triples) (fun u v l => u^i*v^j*l^k) (tripleMoment i j k) :=
  hc.triple_limit i j k hp

private theorem limit_triple1_0 (hc : Regular c B) :
    LimitValue (fun n => (c n).triples) (fun u v l => triple1_0 (fun i j k => u^i*v^j*l^k))
      (triple1_0 tripleMoment) := by
  have hl := triple_linear c
  exact ((mono hc 0 0 1 (by decide)).scale hl (41272558929/15625000000))

private theorem limit_triple2_0 (hc : Regular c B) :
    LimitValue (fun n => (c n).triples) (fun u v l => triple2_0 (fun i j k => u^i*v^j*l^k))
      (triple2_0 tripleMoment) := by
  have hl := triple_linear c
  exact ((((mono hc 0 0 2 (by decide)).scale hl (4424252679/125000000000)).add
      ((mono hc 0 1 1 (by decide)).scale hl (4424252679/125000000000)) hl).add
      ((mono hc 1 0 1 (by decide)).scale hl (4424252679/125000000000)) hl)

private theorem limit_triple3_0 (hc : Regular c B) :
    LimitValue (fun n => (c n).triples) (fun u v l => triple3_0 (fun i j k => u^i*v^j*l^k))
      (triple3_0 tripleMoment) := by
  have hl := triple_linear c
  exact (((((((mono hc 0 0 3 (by decide)).scale hl (-259368661031/93750000000)).add
      ((mono hc 0 1 2 (by decide)).scale hl (869290310513/125000000000)) hl).add
      ((mono hc 0 2 1 (by decide)).scale hl (-56061444537/125000000000)) hl).add
      ((mono hc 1 0 2 (by decide)).scale hl (-56061444537/125000000000)) hl).add
      ((mono hc 1 1 1 (by decide)).scale hl (-56061444537/125000000000)) hl).add
      ((mono hc 2 0 1 (by decide)).scale hl (-56061444537/125000000000)) hl)

private theorem limit_triple4_0 (hc : Regular c B) :
    LimitValue (fun n => (c n).triples) (fun u v l => triple4_0 (fun i j k => u^i*v^j*l^k))
      (triple4_0 tripleMoment) := by
  have hl := triple_linear c
  exact (((((((((((mono hc 0 0 4 (by decide)).scale hl (-299493597091/750000000000)).add
      ((mono hc 0 1 3 (by decide)).scale hl (284586517309/375000000000)) hl).add
      ((mono hc 0 2 2 (by decide)).scale hl (284586517309/250000000000)) hl).add
      ((mono hc 0 3 1 (by decide)).scale hl (-2484513297/125000000000)) hl).add
      ((mono hc 1 0 3 (by decide)).scale hl (-153473568491/375000000000)) hl).add
      ((mono hc 1 1 2 (by decide)).scale hl (284586517309/250000000000)) hl).add
      ((mono hc 1 2 1 (by decide)).scale hl (-7453539891/250000000000)) hl).add
      ((mono hc 2 0 2 (by decide)).scale hl (-7453539891/250000000000)) hl).add
      ((mono hc 2 1 1 (by decide)).scale hl (-7453539891/250000000000)) hl).add
      ((mono hc 3 0 1 (by decide)).scale hl (-2484513297/125000000000)) hl)

private theorem limit_triple5_0 (hc : Regular c B) :
    LimitValue (fun n => (c n).triples) (fun u v l => triple5_0 (fun i j k => u^i*v^j*l^k))
      (triple5_0 tripleMoment) := by
  have hl := triple_linear c
  exact (((((((((((mono hc 0 0 5 (by decide)).scale hl (26046581381/125000000000)).add
      ((mono hc 0 1 4 (by decide)).scale hl (-17972828833/37500000000)) hl).add
      ((mono hc 0 2 3 (by decide)).scale hl (-17972828833/18750000000)) hl).add
      ((mono hc 0 3 2 (by decide)).scale hl (-17972828833/18750000000)) hl).add
      ((mono hc 0 4 1 (by decide)).scale hl (-1979815257/25000000000)) hl).add
      ((mono hc 1 0 4 (by decide)).scale hl (6016691531/18750000000)) hl).add
      ((mono hc 1 1 3 (by decide)).scale hl (-17972828833/18750000000)) hl).add
      ((mono hc 1 2 2 (by decide)).scale hl (-17972828833/12500000000)) hl).add
      ((mono hc 1 3 1 (by decide)).scale hl (-1979815257/12500000000)) hl).add
      ((mono hc 2 0 3 (by decide)).scale hl (18127320353/75000000000)) hl)

private theorem limit_triple5_1 (hc : Regular c B) :
    LimitValue (fun n => (c n).triples) (fun u v l => triple5_1 (fun i j k => u^i*v^j*l^k))
      (triple5_1 tripleMoment) := by
  have hl := triple_linear c
  exact ((((((mono hc 2 1 2 (by decide)).scale hl (-17972828833/12500000000)).add
      ((mono hc 2 2 1 (by decide)).scale hl (-5939445771/25000000000)) hl).add
      ((mono hc 3 0 2 (by decide)).scale hl (-1979815257/12500000000)) hl).add
      ((mono hc 3 1 1 (by decide)).scale hl (-1979815257/12500000000)) hl).add
      ((mono hc 4 0 1 (by decide)).scale hl (-1979815257/25000000000)) hl)

private theorem limit_triple6_0 (hc : Regular c B) :
    LimitValue (fun n => (c n).triples) (fun u v l => triple6_0 (fun i j k => u^i*v^j*l^k))
      (triple6_0 tripleMoment) := by
  have hl := triple_linear c
  exact (((((((((((mono hc 0 0 6 (by decide)).scale hl (51802919/6250000000)).add
      ((mono hc 0 1 5 (by decide)).scale hl (2716588749/12500000000)) hl).add
      ((mono hc 0 2 4 (by decide)).scale hl (2716588749/5000000000)) hl).add
      ((mono hc 0 3 3 (by decide)).scale hl (905529583/1250000000)) hl).add
      ((mono hc 0 4 2 (by decide)).scale hl (2716588749/5000000000)) hl).add
      ((mono hc 0 5 1 (by decide)).scale hl (478666251/3125000000)) hl).add
      ((mono hc 1 0 5 (by decide)).scale hl (1423558773/25000000000)) hl).add
      ((mono hc 1 1 4 (by decide)).scale hl (2716588749/5000000000)) hl).add
      ((mono hc 1 2 3 (by decide)).scale hl (2716588749/2500000000)) hl).add
      ((mono hc 1 3 2 (by decide)).scale hl (2716588749/2500000000)) hl)

private theorem limit_triple6_1 (hc : Regular c B) :
    LimitValue (fun n => (c n).triples) (fun u v l => triple6_1 (fun i j k => u^i*v^j*l^k))
      (triple6_1 tripleMoment) := by
  have hl := triple_linear c
  exact (((((((((((mono hc 1 4 1 (by decide)).scale hl (478666251/1250000000)).add
      ((mono hc 2 0 4 (by decide)).scale hl (1112741259/5000000000)) hl).add
      ((mono hc 2 1 3 (by decide)).scale hl (2716588749/2500000000)) hl).add
      ((mono hc 2 2 2 (by decide)).scale hl (8149766247/5000000000)) hl).add
      ((mono hc 2 3 1 (by decide)).scale hl (478666251/625000000)) hl).add
      ((mono hc 3 0 3 (by decide)).scale hl (1009135421/2500000000)) hl).add
      ((mono hc 3 1 2 (by decide)).scale hl (2716588749/2500000000)) hl).add
      ((mono hc 3 2 1 (by decide)).scale hl (478666251/625000000)) hl).add
      ((mono hc 4 0 2 (by decide)).scale hl (478666251/1250000000)) hl).add
      ((mono hc 4 1 1 (by decide)).scale hl (478666251/1250000000)) hl)

private theorem limit_triple6_2 (hc : Regular c B) :
    LimitValue (fun n => (c n).triples) (fun u v l => triple6_2 (fun i j k => u^i*v^j*l^k))
      (triple6_2 tripleMoment) := by
  have hl := triple_linear c
  exact ((mono hc 5 0 1 (by decide)).scale hl (478666251/3125000000))

private theorem limit_triple7_0 (hc : Regular c B) :
    LimitValue (fun n => (c n).triples) (fun u v l => triple7_0 (fun i j k => u^i*v^j*l^k))
      (triple7_0 tripleMoment) := by
  have hl := triple_linear c
  exact (((((((((((mono hc 0 0 7 (by decide)).scale hl (41062269543/437500000000)).add
      ((mono hc 0 1 6 (by decide)).scale hl (-25216885707/125000000000)) hl).add
      ((mono hc 0 2 5 (by decide)).scale hl (-75650657121/125000000000)) hl).add
      ((mono hc 0 3 4 (by decide)).scale hl (-25216885707/25000000000)) hl).add
      ((mono hc 0 4 3 (by decide)).scale hl (-25216885707/25000000000)) hl).add
      ((mono hc 0 5 2 (by decide)).scale hl (-75650657121/125000000000)) hl).add
      ((mono hc 0 6 1 (by decide)).scale hl (-6279984207/125000000000)) hl).add
      ((mono hc 1 0 6 (by decide)).scale hl (31593818793/125000000000)) hl).add
      ((mono hc 1 1 5 (by decide)).scale hl (-75650657121/125000000000)) hl).add
      ((mono hc 1 2 4 (by decide)).scale hl (-75650657121/50000000000)) hl)

private theorem limit_triple7_1 (hc : Regular c B) :
    LimitValue (fun n => (c n).triples) (fun u v l => triple7_1 (fun i j k => u^i*v^j*l^k))
      (triple7_1 tripleMoment) := by
  have hl := triple_linear c
  exact (((((((((((mono hc 1 3 3 (by decide)).scale hl (-25216885707/12500000000)).add
      ((mono hc 1 4 2 (by decide)).scale hl (-75650657121/50000000000)) hl).add
      ((mono hc 1 5 1 (by decide)).scale hl (-18839952621/125000000000)) hl).add
      ((mono hc 2 0 5 (by decide)).scale hl (66376104129/125000000000)) hl).add
      ((mono hc 2 1 4 (by decide)).scale hl (-75650657121/50000000000)) hl).add
      ((mono hc 2 2 3 (by decide)).scale hl (-75650657121/25000000000)) hl).add
      ((mono hc 2 3 2 (by decide)).scale hl (-75650657121/25000000000)) hl).add
      ((mono hc 2 4 1 (by decide)).scale hl (-18839952621/50000000000)) hl).add
      ((mono hc 3 0 4 (by decide)).scale hl (12656917293/25000000000)) hl).add
      ((mono hc 3 1 3 (by decide)).scale hl (-25216885707/12500000000)) hl)

private theorem limit_triple7_2 (hc : Regular c B) :
    LimitValue (fun n => (c n).triples) (fun u v l => triple7_2 (fun i j k => u^i*v^j*l^k))
      (triple7_2 tripleMoment) := by
  have hl := triple_linear c
  exact (((((((((mono hc 3 2 2 (by decide)).scale hl (-75650657121/25000000000)).add
      ((mono hc 3 3 1 (by decide)).scale hl (-6279984207/12500000000)) hl).add
      ((mono hc 4 0 3 (by decide)).scale hl (3188466543/25000000000)) hl).add
      ((mono hc 4 1 2 (by decide)).scale hl (-75650657121/50000000000)) hl).add
      ((mono hc 4 2 1 (by decide)).scale hl (-18839952621/50000000000)) hl).add
      ((mono hc 5 0 2 (by decide)).scale hl (-18839952621/125000000000)) hl).add
      ((mono hc 5 1 1 (by decide)).scale hl (-18839952621/125000000000)) hl).add
      ((mono hc 6 0 1 (by decide)).scale hl (-6279984207/125000000000)) hl)

private theorem limit_triple8_0 (hc : Regular c B) :
    LimitValue (fun n => (c n).triples) (fun u v l => triple8_0 (fun i j k => u^i*v^j*l^k))
      (triple8_0 tripleMoment) := by
  have hl := triple_linear c
  exact (((((((((((mono hc 0 0 8 (by decide)).scale hl (-1982551601/35000000000)).add
      ((mono hc 0 1 7 (by decide)).scale hl (1982551601/26250000000)) hl).add
      ((mono hc 0 2 6 (by decide)).scale hl (1982551601/7500000000)) hl).add
      ((mono hc 0 3 5 (by decide)).scale hl (1982551601/3750000000)) hl).add
      ((mono hc 0 4 4 (by decide)).scale hl (1982551601/3000000000)) hl).add
      ((mono hc 0 5 3 (by decide)).scale hl (1982551601/3750000000)) hl).add
      ((mono hc 0 6 2 (by decide)).scale hl (1982551601/7500000000)) hl).add
      ((mono hc 1 0 7 (by decide)).scale hl (-1982551601/10500000000)) hl).add
      ((mono hc 1 1 6 (by decide)).scale hl (1982551601/7500000000)) hl).add
      ((mono hc 1 2 5 (by decide)).scale hl (1982551601/2500000000)) hl)

private theorem limit_triple8_1 (hc : Regular c B) :
    LimitValue (fun n => (c n).triples) (fun u v l => triple8_1 (fun i j k => u^i*v^j*l^k))
      (triple8_1 tripleMoment) := by
  have hl := triple_linear c
  exact (((((((((((mono hc 1 3 4 (by decide)).scale hl (1982551601/1500000000)).add
      ((mono hc 1 4 3 (by decide)).scale hl (1982551601/1500000000)) hl).add
      ((mono hc 1 5 2 (by decide)).scale hl (1982551601/2500000000)) hl).add
      ((mono hc 2 0 6 (by decide)).scale hl (-1982551601/3750000000)) hl).add
      ((mono hc 2 1 5 (by decide)).scale hl (1982551601/2500000000)) hl).add
      ((mono hc 2 2 4 (by decide)).scale hl (1982551601/1000000000)) hl).add
      ((mono hc 2 3 3 (by decide)).scale hl (1982551601/750000000)) hl).add
      ((mono hc 2 4 2 (by decide)).scale hl (1982551601/1000000000)) hl).add
      ((mono hc 3 0 5 (by decide)).scale hl (-1982551601/2500000000)) hl).add
      ((mono hc 3 1 4 (by decide)).scale hl (1982551601/1500000000)) hl)

private theorem limit_triple8_2 (hc : Regular c B) :
    LimitValue (fun n => (c n).triples) (fun u v l => triple8_2 (fun i j k => u^i*v^j*l^k))
      (triple8_2 tripleMoment) := by
  have hl := triple_linear c
  exact ((((((((mono hc 3 2 3 (by decide)).scale hl (1982551601/750000000)).add
      ((mono hc 3 3 2 (by decide)).scale hl (1982551601/750000000)) hl).add
      ((mono hc 4 0 4 (by decide)).scale hl (-1982551601/3000000000)) hl).add
      ((mono hc 4 1 3 (by decide)).scale hl (1982551601/1500000000)) hl).add
      ((mono hc 4 2 2 (by decide)).scale hl (1982551601/1000000000)) hl).add
      ((mono hc 5 0 3 (by decide)).scale hl (-1982551601/7500000000)) hl).add
      ((mono hc 5 1 2 (by decide)).scale hl (1982551601/2500000000)) hl)

private theorem limit_triple9_0 (hc : Regular c B) :
    LimitValue (fun n => (c n).triples) (fun u v l => triple9_0 (fun i j k => u^i*v^j*l^k))
      (triple9_0 tripleMoment) := by
  have hl := triple_linear c
  exact (((((((((((mono hc 0 0 9 (by decide)).scale hl (14240327/1800000000)).add
      ((mono hc 0 1 8 (by decide)).scale hl (-14240327/1400000000)) hl).add
      ((mono hc 0 2 7 (by decide)).scale hl (-14240327/350000000)) hl).add
      ((mono hc 0 3 6 (by decide)).scale hl (-14240327/150000000)) hl).add
      ((mono hc 0 4 5 (by decide)).scale hl (-14240327/100000000)) hl).add
      ((mono hc 0 5 4 (by decide)).scale hl (-14240327/100000000)) hl).add
      ((mono hc 0 6 3 (by decide)).scale hl (-14240327/150000000)) hl).add
      ((mono hc 0 7 2 (by decide)).scale hl (-14240327/350000000)) hl).add
      ((mono hc 1 0 8 (by decide)).scale hl (42720981/1400000000)) hl).add
      ((mono hc 1 1 7 (by decide)).scale hl (-14240327/350000000)) hl)

private theorem limit_triple9_1 (hc : Regular c B) :
    LimitValue (fun n => (c n).triples) (fun u v l => triple9_1 (fun i j k => u^i*v^j*l^k))
      (triple9_1 tripleMoment) := by
  have hl := triple_linear c
  exact (((((((((((mono hc 1 2 6 (by decide)).scale hl (-14240327/100000000)).add
      ((mono hc 1 3 5 (by decide)).scale hl (-14240327/50000000)) hl).add
      ((mono hc 1 4 4 (by decide)).scale hl (-14240327/40000000)) hl).add
      ((mono hc 1 5 3 (by decide)).scale hl (-14240327/50000000)) hl).add
      ((mono hc 1 6 2 (by decide)).scale hl (-14240327/100000000)) hl).add
      ((mono hc 2 0 7 (by decide)).scale hl (14240327/140000000)) hl).add
      ((mono hc 2 1 6 (by decide)).scale hl (-14240327/100000000)) hl).add
      ((mono hc 2 2 5 (by decide)).scale hl (-42720981/100000000)) hl).add
      ((mono hc 2 3 4 (by decide)).scale hl (-14240327/20000000)) hl).add
      ((mono hc 2 4 3 (by decide)).scale hl (-14240327/20000000)) hl)

private theorem limit_triple9_2 (hc : Regular c B) :
    LimitValue (fun n => (c n).triples) (fun u v l => triple9_2 (fun i j k => u^i*v^j*l^k))
      (triple9_2 tripleMoment) := by
  have hl := triple_linear c
  exact (((((((((((mono hc 2 5 2 (by decide)).scale hl (-42720981/100000000)).add
      ((mono hc 3 0 6 (by decide)).scale hl (14240327/75000000)) hl).add
      ((mono hc 3 1 5 (by decide)).scale hl (-14240327/50000000)) hl).add
      ((mono hc 3 2 4 (by decide)).scale hl (-14240327/20000000)) hl).add
      ((mono hc 3 3 3 (by decide)).scale hl (-14240327/15000000)) hl).add
      ((mono hc 3 4 2 (by decide)).scale hl (-14240327/20000000)) hl).add
      ((mono hc 4 0 5 (by decide)).scale hl (42720981/200000000)) hl).add
      ((mono hc 4 1 4 (by decide)).scale hl (-14240327/40000000)) hl).add
      ((mono hc 4 2 3 (by decide)).scale hl (-14240327/20000000)) hl).add
      ((mono hc 4 3 2 (by decide)).scale hl (-14240327/20000000)) hl)

private theorem limit_triple9_3 (hc : Regular c B) :
    LimitValue (fun n => (c n).triples) (fun u v l => triple9_3 (fun i j k => u^i*v^j*l^k))
      (triple9_3 tripleMoment) := by
  have hl := triple_linear c
  exact ((((((mono hc 5 0 4 (by decide)).scale hl (14240327/100000000)).add
      ((mono hc 5 1 3 (by decide)).scale hl (-14240327/50000000)) hl).add
      ((mono hc 5 2 2 (by decide)).scale hl (-42720981/100000000)) hl).add
      ((mono hc 6 0 3 (by decide)).scale hl (14240327/300000000)) hl).add
      ((mono hc 6 1 2 (by decide)).scale hl (-14240327/100000000)) hl)

theorem triple_limit (hc : Regular c B) :
    Tendsto (fun n => (c n).triples triplePoly) atTop (𝓝 (tripleForm tripleMoment)) := by
  have hl := triple_linear c
  have he : triplePoly = fun u v l => tripleForm (fun i j k => u^i*v^j*l^k) := by
    funext u v l
    exact triple_identity u v l
  rw [he]
  exact (((((((((((((((((((limit_triple1_0 hc).add
      (limit_triple2_0 hc) hl).add
      (limit_triple3_0 hc) hl).add
      (limit_triple4_0 hc) hl).add
      (limit_triple5_0 hc) hl).add
      (limit_triple5_1 hc) hl).add
      (limit_triple6_0 hc) hl).add
      (limit_triple6_1 hc) hl).add
      (limit_triple6_2 hc) hl).add
      (limit_triple7_0 hc) hl).add
      (limit_triple7_1 hc) hl).add
      (limit_triple7_2 hc) hl).add
      (limit_triple8_0 hc) hl).add
      (limit_triple8_1 hc) hl).add
      (limit_triple8_2 hc) hl).add
      (limit_triple9_0 hc) hl).add
      (limit_triple9_1 hc) hl).add
      (limit_triple9_2 hc) hl).add
      (limit_triple9_3 hc) hl)

end ThreeSieve.Certificate
