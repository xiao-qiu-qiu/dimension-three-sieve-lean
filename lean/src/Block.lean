import ShortForms

namespace ThreeSieve
noncomputable section

def block (e a v l : ℝ) : ℝ :=
  (∫ y in a..(a+l), (d₀+y-a)^2 * (W y+e)) +
  (∫ y in (a+l)..(a+v), l^2 * (W y+e)) +
  (∫ y in (a+v)..(a+v+l), (d₀+y-(a+v+l))^2 * (W y+e))

def pairPoly (u v : ℝ) := block (-tol) 0 u v

def triplePoly (u v l : ℝ) := block tol 0 v l + block tol u v l

end
end ThreeSieve
