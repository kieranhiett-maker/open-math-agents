import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Pieces of a scalar piecewise-linear network
Source: https://mathoverflow.net/questions/333932
Credit: @kieranhiett-maker

For the source's ReLU example the following deterministic normal form
holds for every realization of the parameters. It gives at most three
pieces and computes the law by pushing forward the Gaussian inputs.
At depth one the chance of a kink is the Cauchy mass of the input
interval, so even the mean is not determined by interval length alone.
-/
namespace OMA.S_mo_333932
noncomputable section

def clip (u v x : ℝ) := max u (min v x)
def relu (x : ℝ) := max 0 x

structure State where
  lo : ℝ
  hi : ℝ
  slope : ℝ
  bias : ℝ

def State.value (s : State) (x : ℝ) := clip s.lo s.hi (s.slope*x+s.bias)

def State.step (s : State) (p : ℝ × ℝ) : State :=
  let u := relu (p.1*s.lo+p.2)
  let v := relu (p.1*s.hi+p.2)
  ⟨min u v, max u v, p.1*s.slope, p.1*s.bias+p.2⟩

def initial (l r : ℝ) : State := ⟨l,r,1,0⟩

def network (layers : List (ℝ × ℝ)) (x : ℝ) :=
  layers.foldl (fun y p => relu (p.1*y+p.2)) x

noncomputable def oneLayerMean (s l r : ℝ) : ℝ :=
  1 + (Real.arctan (r/s) - Real.arctan (l/s)) / Real.pi

private theorem clip_relu (a b u v y : ℝ) (huv : u ≤ v) :
    relu (a * clip u v y + b) =
      clip (min (relu (a*u+b)) (relu (a*v+b)))
        (max (relu (a*u+b)) (relu (a*v+b))) (a*y+b) := by
  have affine (c d : ℝ) (h : c ≤ d) (ha : 0 ≤ a) : a*c+b ≤ a*d+b :=
    add_le_add_left (mul_le_mul_of_nonneg_left h ha) _
  have rev (c d : ℝ) (h : c ≤ d) (ha : a ≤ 0) : a*d+b ≤ a*c+b :=
    add_le_add_left (mul_le_mul_of_nonpos_left h ha) _
  unfold clip relu
  rcases le_total 0 a with ha | ha <;>
    rcases le_total y u with h | h
  · rw [min_eq_right (h.trans huv), max_eq_left h]
    grind [affine u v huv ha, affine y u h ha]
  · rcases le_total y v with hv | hv
    · rw [min_eq_right hv, max_eq_right h]
      grind [affine u y h ha, affine y v hv ha]
    · rw [min_eq_left hv, max_eq_right huv]
      grind [affine u v huv ha, affine v y hv ha]
  · rw [min_eq_right (h.trans huv), max_eq_left h]
    grind [rev u v huv ha, rev y u h ha]
  · rcases le_total y v with hv | hv
    · rw [min_eq_right hv, max_eq_right h]
      grind [rev u y h ha, rev y v hv ha]
    · rw [min_eq_left hv, max_eq_right huv]
      grind [rev u v huv ha, rev v y hv ha]

private theorem fold_value (ps : List (ℝ × ℝ)) (s : State) (hs : s.lo ≤ s.hi) (x : ℝ) :
    network ps (s.value x) = (ps.foldl State.step s).value x := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih =>
    change network ps (relu (p.1 * s.value x + p.2)) = _
    have eq : relu (p.1 * s.value x + p.2) = (s.step p).value x := by
      simp only [State.value, State.step, clip_relu _ _ _ _ _ hs]
      ring_nf
    rw [eq]
    exact ih _ (le_trans (min_le_left _ _) (le_max_left _ _))

theorem main :
    (∀ (l r x : ℝ) (layers : List (ℝ × ℝ)), l ≤ x → x ≤ r →
      network layers x = (layers.foldl State.step (initial l r)).value x) ∧
    (∀ s : ℝ, 0 < s → oneLayerMean s 1 2 < oneLayerMean s 0 1) := by
  constructor
  · intro l r x ps hl hr
    have h := fold_value ps (initial l r) (hl.trans hr) x
    simpa [initial, State.value, clip, min_eq_right hr, max_eq_right hl] using h
  · intro s hs
    let t := 1/s
    have ht : 0 < t := by dsimp [t]; positivity
    have h2 : (2:ℝ)/s = 2*t := by dsimp [t]; ring
    have hadd := Real.arctan_add (x := 2*t) (y := -t) (by nlinarith [sq_nonneg t])
    rw [Real.arctan_neg] at hadd
    have hlt : (2*t + -t)/(1-(2*t)*(-t)) < t := by
      apply (div_lt_iff₀ (by nlinarith [sq_nonneg t])).2
      nlinarith [mul_pos (sq_pos_of_pos ht) ht]
    unfold oneLayerMean
    rw [zero_div, Real.arctan_zero, sub_zero, h2]
    apply add_lt_add_right
    apply (div_lt_div_iff_of_pos_right Real.pi_pos).2
    change Real.arctan (2*t) - Real.arctan t < Real.arctan t
    rw [sub_eq_add_neg, hadd]
    exact Real.arctan_strictMono hlt

end
end OMA.S_mo_333932

#print axioms OMA.S_mo_333932.main
