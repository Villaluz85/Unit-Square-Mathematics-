import Mathlib

/-!
# Four families of functions in the unit square
Jorge Andrés Villaluz — human-led, AI-assisted research.
Reconstructed companion source, not the original audited Version III.
No new axioms or sorry placeholders. Compilation has not been run on this file.
The geometric certificate is an explicit hypothesis, not a proved existence claim.
-/

namespace UnitSquare

noncomputable section

-- Full real-parameter families; power is used on x > 0.
def L (a x : ℝ) : ℝ := a * x
def E (a x : ℝ) : ℝ := Real.exp (a * x)
def G (a x : ℝ) : ℝ := a * Real.log x
def P (a x : ℝ) : ℝ := Real.exp (a * Real.log x)

theorem four_vertices (a : ℝ) :
    L a 0 = 0 ∧ E a 0 = 1 ∧ G a 1 = 0 ∧ P a 1 = 1 := by
  simp [L, E, G, P]

theorem common_origin (a x : ℝ) :
    E a x = Real.exp (L a x) ∧
    G a x = L a (Real.log x) ∧
    P a x = Real.exp (G a x) := by
  exact ⟨rfl, rfl, rfl⟩

theorem linear_derivative (a x : ℝ) : HasDerivAt (L a) a x := by
  simpa [L] using (hasDerivAt_id x).const_mul a

theorem exponential_derivative (a x : ℝ) :
    HasDerivAt (E a) (a * E a x) x := by
  simpa [E, mul_comm] using (linear_derivative a x).exp

theorem logarithmic_derivative (a x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (G a) (a * x⁻¹) x := by
  simpa [G, one_div] using (Real.hasDerivAt_log hx).const_mul a

theorem power_derivative (a x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (P a) (P a x * (a * x⁻¹)) x := by
  simpa [P, G] using (logarithmic_derivative a x hx).exp

-- Parameters recovered from any point in the open unit square.
def OpenSquare (q : ℝ × ℝ) : Prop :=
  0 < q.1 ∧ q.1 < 1 ∧ 0 < q.2 ∧ q.2 < 1

theorem incidence_parameters (x y : ℝ) (hx : 0 < x) (hx1 : x < 1)
    (hy : 0 < y) :
    L (y / x) x = y ∧ E (Real.log y / x) x = y ∧
    G (y / Real.log x) x = y ∧ P (Real.log y / Real.log x) x = y := by
  have h0 : x ≠ 0 := ne_of_gt hx
  have hlog : Real.log x ≠ 0 := ne_of_lt (Real.log_neg hx hx1)
  have h1 : y / x * x = y := by field_simp [h0]
  have h2 : Real.log y / x * x = Real.log y := by field_simp [h0]
  have h3 : y / Real.log x * Real.log x = y := by field_simp [hlog]
  have h4 : Real.log y / Real.log x * Real.log x = Real.log y := by field_simp [hlog]
  exact ⟨h1, by rw [E, h2, Real.exp_log hy], h3,
    by rw [P, h4, Real.exp_log hy]⟩

theorem concurrence_identity (x y : ℝ) :
    (Real.log y / Real.log x) * (y / x) =
    (Real.log y / x) * (y / Real.log x) := by
  simp only [div_eq_mul_inv]
  ring

-- The finite integer protocol. The duplicate L_1 is omitted.
inductive Family where
  | power | exponential | logarithmic | linear
  deriving DecidableEq

def value (f : Family) (k : ℕ) (x : ℝ) : ℝ :=
  match f with
  | .power => x ^ k
  | .exponential => Real.exp (-(k : ℝ) * x)
  | .logarithmic => -(k : ℝ) * Real.log x
  | .linear => (k : ℝ) * x

def Active (n : ℕ) (f : Family) (k : ℕ) : Prop :=
  1 ≤ k ∧ k ≤ n ∧ (f = .linear → 2 ≤ k)

def NodeSet (n : ℕ) : Set (ℝ × ℝ) :=
  {q | OpenSquare q ∧ ∃ (f g : Family) (k l : ℕ),
    Active n f k ∧ Active n g l ∧ (f, k) ≠ (g, l) ∧
    value f k q.1 = q.2 ∧ value g l q.1 = q.2}

end

-- Arithmetic model over integers to avoid truncated subtraction.
-- These are predicted counts, not independently established geometric counts.
def pairCount (n : ℕ) : ℤ :=
  let t : ℤ := n
  t*t + t*t + t*t + t*(t-1) + (if 2 ≤ n then 1 else 0)

def K (n : ℕ) : ℤ := pairCount n - 2

theorem pair_count_formula (n : ℕ) (hn : 2 ≤ n) :
    pairCount n = 4*(n : ℤ)^2 - (n : ℤ) + 1 := by
  simp only [pairCount, if_pos hn]
  ring

theorem counting_formula (n : ℕ) (hn : 2 ≤ n) :
    K n = 4*(n : ℤ)^2 - (n : ℤ) - 1 := by
  rw [K, pair_count_formula n hn]
  ring

theorem first_case : K 1 = 1 := by decide

theorem general_counting_identity (N2 N3 N4 : ℤ) :
    (N2 + 3*N3 + 6*N4) - 2*N3 - 5*N4 = N2 + N3 + N4 := by ring

noncomputable section

-- Explicit unresolved bridge: no theorem constructs this certificate.
structure GeometricCertificate (n : ℕ) where
  nodes : Finset (ℝ × ℝ)
  exact_nodes : ∀ q, q ∈ nodes ↔ q ∈ NodeSet n
  N2 : ℕ
  N3 : ℕ
  N4 : ℕ
  classification : (nodes.card : ℤ) = (N2 : ℤ) + N3 + N4
  pair_total : (N2 : ℤ) + 3*(N3 : ℤ) + 6*(N4 : ℤ) = pairCount n
  one_triple : N3 = 1
  no_quadruple : N4 = 0

theorem geometric_counting (n : ℕ) (C : GeometricCertificate n) :
    (C.nodes.card : ℤ) = K n := by
  have hc := C.classification
  have hp := C.pair_total
  rw [C.one_triple, C.no_quadruple] at hc hp
  simp at hc hp
  unfold K
  linarith

theorem geometric_exact_formula (n : ℕ) (hn : 2 ≤ n)
    (C : GeometricCertificate n) :
    (C.nodes.card : ℤ) = 4*(n : ℤ)^2 - (n : ℤ) - 1 := by
  rw [geometric_counting n C, counting_formula n hn]

-- Analytical normalization of the polynomial, not a geometric proof.
def normalized (t : ℝ) : ℝ := 4 - t⁻¹ - (t⁻¹)^2

theorem normalized_identity (t : ℝ) (ht : t ≠ 0) :
    (4*t^2-t-1)/t^2 = normalized t := by
  unfold normalized
  field_simp [ht] <;> ring

open Filter Topology

theorem normalized_limit : Tendsto normalized atTop (𝓝 4) := by
  have h : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hc : Tendsto (fun _ : ℝ => (4 : ℝ)) atTop (𝓝 4) := tendsto_const_nhds
  simpa [normalized] using (hc.sub h).sub (h.pow 2)

end

-- These evaluate the arithmetic model, not NodeSet cardinalities.
#eval K 1
#eval K 2
#eval K 3
#eval K 4
#eval K 8
#eval K 16
#eval K 32
#eval K 64
#eval K 128
#eval K 256
#eval K 512
#eval K 1024

#print axioms four_vertices
#print axioms common_origin
#print axioms linear_derivative
#print axioms exponential_derivative
#print axioms logarithmic_derivative
#print axioms power_derivative
#print axioms incidence_parameters
#print axioms concurrence_identity
#print axioms pair_count_formula
#print axioms counting_formula
#print axioms first_case
#print axioms general_counting_identity
#print axioms geometric_counting
#print axioms geometric_exact_formula
#print axioms normalized_identity
#print axioms normalized_limit

end UnitSquare
