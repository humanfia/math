-- HS port (seed package oai_304_hilbert_smith, 2026-10-19). Source: our own LOT tree
-- hilbert_smith_padic_dimension_three, lib 73afa41051ce, obligation o009 `newman_boundary_setup` (accepted at 7765fbf302ed),
-- file Submission/Obl/newman_boundary_setup/Inversion.lean. Proved there under the same toolchain and pins (Lean v4.35.0-rc3,
-- Mathlib 5e0c4e5, lean-pool e9d53e9c). Changes: names and module paths renamed
-- Submission.Obl.* -> Submission.Seed.HSPort.*, Submission.Seed.HilbertSmith ->
-- Submission.Seed.HSPort.HilbertSmith, Submission.<obligation> ->
-- Submission.Seed.HSPort.<obligation>; nothing else. Authors: the LOT sessions of that
-- tree (<team>); license: ours.
-- Dimension-generic adaptation of Submission.Seed.HSPort.newman_boundary_setup.Inversion
-- from Submission/Seed/HSPort/newman_boundary_setup/Inversion.lean.
import Submission.Obl.hs304_newman_boundary.Boundary.MaximalBall

open Set Metric Topology EuclideanGeometry

namespace Submission.Obl.hs304_newman_boundary.Boundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def normalizedInversion (a : E) (r : ℝ) (hr : 0 < r) :
    OpenPartialHomeomorph E E where
  toFun x := inversion a (Real.sqrt r) x - a
  invFun y := inversion a (Real.sqrt r) (y + a)
  source := {a}ᶜ
  target := {0}ᶜ
  map_source' := by
    intro x hx
    simpa only [mem_compl_iff, mem_singleton_iff, sub_eq_zero,
      inversion_eq_center (Real.sqrt_pos.mpr hr).ne'] using hx
  map_target' := by
    intro y hy
    simpa [inversion_eq_center (Real.sqrt_pos.mpr hr).ne'] using hy
  left_inv' := by
    intro x hx
    simp [inversion_inversion, (Real.sqrt_pos.mpr hr).ne']
  right_inv' := by
    intro y hy
    simp [inversion_inversion, (Real.sqrt_pos.mpr hr).ne']
  open_source := isClosed_singleton.isOpen_compl
  open_target := isClosed_singleton.isOpen_compl
  continuousOn_toFun :=
    (continuousOn_const.inversion continuousOn_const continuousOn_id
      (fun _ hx => hx)).sub continuousOn_const
  continuousOn_invFun :=
    continuousOn_const.inversion continuousOn_const
      (continuousOn_id.add continuousOn_const) (by simp)

theorem norm_normalizedInversion (a x : E) (r : ℝ) (hr : 0 < r) :
    ‖normalizedInversion a r hr x‖ = r / dist x a := by
  change ‖inversion a (Real.sqrt r) x - a‖ = _
  rw [← dist_eq_norm, dist_inversion_center, Real.sq_sqrt hr.le]

/-- Flatten the two subtype conditions used when removing a point from a domain. -/
def puncturedSubtype (V : Set E) (a : E) :
    {x : V | (x : E) ≠ a} ≃ₜ (V ∩ {a}ᶜ : Set E) where
  toFun x := ⟨x.1.1, x.1.2, x.2⟩
  invFun x := ⟨⟨x.1, x.2.1⟩, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- After inversion, the moved locus is inside the unit ball and accumulates at
a point of the unit sphere. -/
theorem normalized_action (V : Set E) (hV : IsOpen V) (h : V ≃ₜ V)
    (n : ℕ) (hperiod : (h : V → V)^[n] = id)
    (a : E) (r : ℝ) (b : V) (hr : 0 < r)
    (hball : closedBall a r ⊆ V)
    (hfix : ∀ x : V, dist (x : E) a ≤ r → h x = x)
    (hbdist : dist (b : E) a = r) (hbcl : b ∈ closure {x : V | h x ≠ x}) :
    ∃ (A : Set E) (g : A ≃ₜ A) (c : A), IsOpen A ∧
      (g : A → A)^[n] = id ∧ ‖(c : E)‖ = 1 ∧
      (∀ x : A, 1 ≤ ‖(x : E)‖ → g x = x) ∧ c ∈ closure {x : A | g x ≠ x} := by
  classical
  have haV : a ∈ V := hball (mem_closedBall_self hr.le)
  let av : V := ⟨a, haV⟩
  have hfa : h av = av := hfix av (by simpa [av] using hr.le)
  let P : Set V := {x | (x : E) ≠ a}
  have hP : IsOpen P :=
    (isClosed_eq continuous_subtype_val (continuous_const (y := a))).isOpen_compl
  have hpiff : ∀ x : V, x ∈ P ↔ h x ∈ P := by
    intro x
    change (x : E) ≠ a ↔ (h x : E) ≠ a
    have heq : (h x : E) = a ↔ (x : E) = a := by
      change (h x : E) = (av : E) ↔ (x : E) = (av : E)
      rw [Subtype.coe_inj, Subtype.coe_inj]
      simpa only [hfa] using h.injective.eq_iff (a := x) (b := av)
    exact heq.not.symm
  let hp : P ≃ₜ P := h.subtype hpiff
  let q := normalizedInversion a r hr
  let A : Set E := q '' (V ∩ {a}ᶜ)
  have hA : IsOpen A := q.isOpen_image_of_subset_source
    (hV.inter isClosed_singleton.isOpen_compl) inter_subset_right
  let e : P ≃ₜ A := (puncturedSubtype V a).trans
    (q.homeomorphOfImageSubsetSource inter_subset_right rfl)
  let g : A ≃ₜ A := e.symm.trans (hp.trans e)
  have hconj : Function.Semiconj e hp g := by
    intro x
    change e (hp x) = e (hp (e.symm (e x)))
    rw [e.symm_apply_apply]
  have hpval : Function.Semiconj (Subtype.val : P → V) hp h := fun _ => rfl
  have hpperiod : (hp : P → P)^[n] = id := by
    funext x
    apply Subtype.ext
    simpa only [hperiod, id_eq] using (hpval.iterate_right n x)
  have hgperiod : (g : A → A)^[n] = id := by
    funext x
    obtain ⟨u, rfl⟩ := e.surjective x
    simpa only [hpperiod, id_eq] using (hconj.iterate_right n u).symm
  have hbe : (b : E) ≠ a := by
    intro heq
    rw [heq, dist_self] at hbdist
    exact hr.ne' hbdist.symm
  let bp : P := ⟨b, hbe⟩
  have heval : ∀ x : P, (e x : E) = q (x.1 : E) := fun _ => rfl
  have hcnorm : ‖(e bp : E)‖ = 1 := by
    rw [heval, norm_normalizedInversion, hbdist, div_self hr.ne']
  have houter : ∀ x : A, 1 ≤ ‖(x : E)‖ → g x = x := by
    intro x hx
    obtain ⟨u, rfl⟩ := e.surjective x
    rw [heval, norm_normalizedInversion] at hx
    have hdpos : 0 < dist (u.1 : E) a := dist_pos.mpr u.2
    have hdu : dist (u.1 : E) a ≤ r := by
      have := (le_div_iff₀ hdpos).mp hx
      simpa using this
    have hpu : hp u = u := Subtype.ext (hfix u.1 hdu)
    rw [← hconj u, hpu]
  have hbpcl : bp ∈ closure {x : P | hp x ≠ x} := by
    have hc : bp ∈ closure ((Subtype.val : P → V) ⁻¹' {x : V | h x ≠ x}) :=
      hP.isOpenMap_subtype_val.preimage_closure_subset_closure_preimage hbcl
    convert hc using 1
    congr 1
    ext x
    change (hp x ≠ x) ↔ h x.1 ≠ x.1
    exact not_congr Subtype.ext_iff
  refine ⟨A, g, e bp, hA, hgperiod, hcnorm, houter, ?_⟩
  apply closure_mono (s := e '' {x : P | hp x ≠ x}) ?_
    ((image_closure_subset_closure_image e.continuous) ⟨bp, hbpcl, rfl⟩)
  rintro _ ⟨u, hu, rfl⟩ hgu
  exact hu (e.injective ((hconj u).trans hgu))

end Submission.Obl.hs304_newman_boundary.Boundary
