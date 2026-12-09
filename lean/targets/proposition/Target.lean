import Mathlib

open scoped BigOperators
open Finset Matrix MvPolynomial

/-- Inverse M-matrices in Sra's Definition 1.3. -/
def SraReciprocalPermanent.InverseMMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j : Fin n, 0 ≤ A i j) ∧ IsUnit A.det ∧
    ∀ i j : Fin n, i ≠ j → A⁻¹ i j ≤ 0

/-- The permanent of the principal submatrix indexed by `S`. -/
noncomputable def SraReciprocalPermanent.principalPermanent {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) : ℝ :=
  (A.submatrix (fun i : S => (i : Fin n)) (fun i : S => (i : Fin n))).permanent

/-- The variable `none` represents `x₀` and `some i` represents `xᵢ₊₁`. -/
noncomputable def SraReciprocalPermanent.reciprocalPolynomial {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) : MvPolynomial (Option (Fin n)) ℝ :=
  ∑ S : Finset (Fin n), C (SraReciprocalPermanent.principalPermanent A S)⁻¹ *
    X none ^ (n - S.card) * ∏ i ∈ S, X (some i)

/-- Homogeneous of degree `d`, with every coefficient of that degree positive. -/
def SraReciprocalPermanent.positiveHomogeneous {n : ℕ} (d : ℕ)
    (f : MvPolynomial (Option (Fin n)) ℝ) : Prop :=
  f.IsHomogeneous d ∧
    ∀ a : Option (Fin n) →₀ ℕ, a.sum (fun _ k => k) = d → 0 < f.coeff a

/-- The Hessian of a homogeneous quadratic is independent of the evaluation point. -/
noncomputable def SraReciprocalPermanent.quadraticHessian {n : ℕ}
    (f : MvPolynomial (Option (Fin n)) ℝ) : Matrix (Option (Fin n)) (Option (Fin n)) ℝ :=
  fun i j => (pderiv i (pderiv j f)).coeff 0

/-- The strict classes of Brändén and Huh, Definition 2.1. -/
def SraReciprocalPermanent.strictlyLorentzian {n : ℕ} :
    (d : ℕ) → MvPolynomial (Option (Fin n)) ℝ → Prop
  | 0, f => SraReciprocalPermanent.positiveHomogeneous 0 f
  | 1, f => SraReciprocalPermanent.positiveHomogeneous 1 f
  | 2, f => SraReciprocalPermanent.positiveHomogeneous 2 f ∧
      ∃ h : (SraReciprocalPermanent.quadraticHessian f).IsHermitian,
        (∀ i : Option (Fin n), h.eigenvalues i ≠ 0) ∧
        ∃! i : Option (Fin n), 0 < h.eigenvalues i
  | k + 3, f => SraReciprocalPermanent.positiveHomogeneous (k + 3) f ∧
      ∀ i : Option (Fin n), SraReciprocalPermanent.strictlyLorentzian (k + 2) (pderiv i f)

/-- Closure of the strict class in the degree-`d` coefficient space. -/
def SraReciprocalPermanent.Lorentzian {n : ℕ} (d : ℕ)
    (f : MvPolynomial (Option (Fin n)) ℝ) : Prop :=
  f.IsHomogeneous d ∧ ∀ ε : ℝ, 0 < ε →
    ∃ g : MvPolynomial (Option (Fin n)) ℝ, SraReciprocalPermanent.strictlyLorentzian d g ∧
      ∀ a : Option (Fin n) →₀ ℕ, a.sum (fun _ k => k) = d →
        |g.coeff a - f.coeff a| < ε

/-- The affirmative assertion in Sra, arXiv:2609.39979v1, §4(d), p. 6. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 0 < n → ∀ A : Matrix (Fin n) (Fin n) ℝ,
    SraReciprocalPermanent.InverseMMatrix A →
      SraReciprocalPermanent.Lorentzian n (SraReciprocalPermanent.reciprocalPolynomial A)
