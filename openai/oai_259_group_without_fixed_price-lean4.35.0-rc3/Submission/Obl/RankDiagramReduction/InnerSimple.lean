import Submission.Obl.RankDiagramReduction.Connectivity
import Submission.Obl.RankDiagramReduction.Local

set_option autoImplicit false

namespace Submission.Obl.RankDiagramReduction.Encoding

theorem inner_simple_of_dipole (hdipole : DipoleShortening)
    {n N d E : ℕ} {L : Type} [Group L]
    (y : Fin n → L) (c : Fin n → Fin 100 → Fin n)
    (A : Finset (Fin n)) (W : List (Fin n × Bool)) (r : Fin N → Fin n)
    (s : Fin N → Bool) (h : Option (Fin N) → ℕ) (q : Fin d → Option (Fin N))
    (p : Option (Fin N) → List (Fin d)) (l : Fin d → Fin n × Bool)
    (g : Fin d → List (Fin n × Bool)) (ρ α φ : Equiv.Perm (Fin d))
    (hinj : rowInjective c A) (hoverlap : rowOverlap c A)
    (hmin : minimumRows c y W N) (hreal : portRealize c A W r s h q p l g ρ)
    (hpair : pairingFin l α) (hsphere : sphericalFin N d E ρ α φ)
    (hfaces : faceEquationsFin y g φ) (hc : connectedFin ρ α) :
    innerSimpleFin q α := by
  classical
  have hi : ∀ v, Function.Injective (c (r v)) := fun v => hinj (r v) (hreal.2.2.1 v)
  have hnoloop : ∀ (v : Fin N) (i : Fin d), q i = some v → q (α i) ≠ some v :=
    fun v i hiv => Submission.Obl.RankDiagramReduction.no_inner_loop
      hreal.1 hreal.2.2.2.2 hpair.2 v i hiv
  have hnodipole : ∀ (v w : Fin N) (i : Fin d), v ≠ w → r v = r w →
      q i = some v → q (α i) ≠ some w := by
    intro v w i hvw hrow hiv hiw
    obtain ⟨T, hlt, heq⟩ := hdipole n c A L inferInstance y W N d E r s h q p l g
      ρ α φ hi hreal hpair hsphere hfaces hc i v w hiv hiw hvw hrow
    have hle := hmin T heq
    omega
  intro v w
  by_cases hvw : v = w
  · subst w
    have hempty : (Finset.univ.filter (fun i : Fin d => q i = some v ∧ q (α i) = some v)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨hiv, hiw⟩ := (Finset.mem_filter.mp hi).2
      exact hnoloop v i hiv hiw
    simp [hempty]
  · rw [if_neg hvw]
    by_cases hrow : r v = r w
    · have hempty : (Finset.univ.filter (fun i : Fin d => q i = some v ∧ q (α i) = some w)) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        obtain ⟨hiv, hiw⟩ := (Finset.mem_filter.mp hi).2
        exact hnodipole v w i hvw hrow hiv hiw
      simp [hempty]
    · exact Submission.Obl.RankDiagramReduction.different_row_edges_le_one
        hreal.1 hreal.2.2.2.2 hpair.2 (hi v)
        (hoverlap (r v) (r w) hrow (hreal.2.2.1 v) (hreal.2.2.1 w))

end Submission.Obl.RankDiagramReduction.Encoding
