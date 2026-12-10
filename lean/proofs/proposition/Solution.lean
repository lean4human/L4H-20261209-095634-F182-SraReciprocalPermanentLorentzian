-- trureturing-ref: 837f9c718ae0607cf45876459311ba4677717d22
import Target
import D5.S3.Combinatorics.Permanental.SraReciprocalPermanentLorentzianRefutation

open D5.S3.Combinatorics.Permanental

private theorem strictlyLorentzian_to_trureturing {n : ℕ} (d : ℕ)
    (f : MvPolynomial (Option (Fin n)) ℝ)
    (hf : SraReciprocalPermanent.strictlyLorentzian d f) :
    SraReciprocalPermanentLorentzianRefutation.strictlyLorentzian d f := by
  induction d generalizing f with
  | zero =>
      simpa only [SraReciprocalPermanent.strictlyLorentzian,
        SraReciprocalPermanentLorentzianRefutation.strictlyLorentzian,
        SraReciprocalPermanent.positiveHomogeneous,
        SraReciprocalPermanentLorentzianRefutation.positiveHomogeneous] using hf
  | succ d ih =>
      rcases d with _ | _ | k
      · simpa only [SraReciprocalPermanent.strictlyLorentzian,
          SraReciprocalPermanentLorentzianRefutation.strictlyLorentzian,
          SraReciprocalPermanent.positiveHomogeneous,
          SraReciprocalPermanentLorentzianRefutation.positiveHomogeneous] using hf
      · rw [SraReciprocalPermanent.strictlyLorentzian] at hf
        rw [SraReciprocalPermanentLorentzianRefutation.strictlyLorentzian]
        refine ⟨?_, ?_⟩
        · simpa only [SraReciprocalPermanent.positiveHomogeneous,
            SraReciprocalPermanentLorentzianRefutation.positiveHomogeneous] using hf.1
        · have hHessian : SraReciprocalPermanent.quadraticHessian f =
              SraReciprocalPermanentLorentzianRefutation.quadraticHessian f := rfl
          let hasRequiredSpectrum (H : Matrix (Option (Fin n)) (Option (Fin n)) ℝ) : Prop :=
            ∃ h : H.IsHermitian,
              (∀ i : Option (Fin n), h.eigenvalues i ≠ 0) ∧
              ∃! i : Option (Fin n), 0 < h.eigenvalues i
          have hSpectrum : hasRequiredSpectrum (SraReciprocalPermanent.quadraticHessian f) :=
            hf.2
          exact Eq.mp (congrArg hasRequiredSpectrum hHessian) hSpectrum
      · rw [SraReciprocalPermanent.strictlyLorentzian] at hf
        rw [SraReciprocalPermanentLorentzianRefutation.strictlyLorentzian]
        refine ⟨?_, fun i => ih _ (hf.2 i)⟩
        simpa only [SraReciprocalPermanent.positiveHomogeneous,
          SraReciprocalPermanentLorentzianRefutation.positiveHomogeneous] using hf.1

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro hTarget
  unfold wishpool_target_prop at hTarget
  refine D5.S3.Combinatorics.Permanental.SraReciprocalPermanentLorentzianRefutation.result ?_
  unfold SraReciprocalPermanentLorentzianRefutation.claim
  intro n hn A hA
  have hInverse : SraReciprocalPermanent.InverseMMatrix A := by
    simpa only [SraReciprocalPermanent.InverseMMatrix,
      SraReciprocalPermanentLorentzianRefutation.InverseMMatrix] using hA
  have hPolynomial : SraReciprocalPermanent.reciprocalPolynomial A =
      SraReciprocalPermanentLorentzianRefutation.reciprocalPolynomial A := by
    simp only [SraReciprocalPermanent.reciprocalPolynomial,
      SraReciprocalPermanentLorentzianRefutation.reciprocalPolynomial,
      SraReciprocalPermanent.principalPermanent, PSW.principalPermanent]
  have hLorentzian := hTarget n hn A hInverse
  unfold SraReciprocalPermanent.Lorentzian at hLorentzian
  rw [hPolynomial] at hLorentzian
  unfold SraReciprocalPermanentLorentzianRefutation.Lorentzian
  refine ⟨hLorentzian.1, ?_⟩
  intro ε hε
  obtain ⟨g, hg, hclose⟩ := hLorentzian.2 ε hε
  exact ⟨g, strictlyLorentzian_to_trureturing n g hg, hclose⟩
