import Mathlib

/-!
# Global coordinates for a static surgery

Adapted from: here:o012
The cut uses the shrinking upper ball motion of x0151, ExteriorSwitch.lean,
and its common endpoint with the three deletion paths from x0119.

Global smooth coordinates for a single static switch near every body
disjoint from a compatible leaf filling. The same endpoint is approached
through the chosen deletion below the cut and the original ball filling
above it. -/

namespace Submission.Lib.StaticSurgeryCoordinates

open Set Filter Topology
open scoped ContDiff Manifold
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

structure Motion (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  perm : ℝ → Equiv.Perm V
  smooth : ContDiff ℝ ∞ (fun p : ℝ × V ↦ perm p.1 p.2)
  smooth_inv : ContDiff ℝ ∞ (fun p : ℝ × V ↦ (perm p.1).symm p.2)

def level (t : ℝ) := Real.smoothTransition (3*t-1)

theorem smooth_level : ContDiff ℝ ∞ level := by
  unfold level
  fun_prop

theorem level_mem (t : ℝ) : level t ∈ Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem level_left {t : ℝ} (ht : t ≤ 1/3) : level t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem level_right {t : ℝ} (ht : 2/3 ≤ t) : level t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

def shear (A : Motion V) (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c) : (ℝ × V) ≃ₘ[ℝ] (ℝ × V) where
  toEquiv := (Equiv.refl ℝ).prodShear (fun h ↦ A.perm (c h))
  contMDiff_toFun := (contDiff_fst.prodMk
    (A.smooth.comp ((hc.comp contDiff_fst).prodMk contDiff_snd))).contMDiff
  contMDiff_invFun := (contDiff_fst.prodMk
    (A.smooth_inv.comp ((hc.comp contDiff_fst).prodMk contDiff_snd))).contMDiff

variable (B L : Motion V)

/-- Use the ball filling on the far side of the cut and the compatible
leaf filling across the middle third of the cylinder. -/
def extension : (ℝ × V) ≃ₘ[ℝ] (ℝ × V) :=
  ((shear L level smooth_level).trans (shear B (fun _ ↦ 1) contDiff_const).symm).trans
    (shear B (fun h ↦ level (2-h)) (smooth_level.comp (contDiff_const.sub contDiff_id)))

theorem extension_apply (h : ℝ) (x : V) :
    extension B L (h,x) =
      (h,B.perm (level (2-h)) ((B.perm 1).symm (L.perm (level h) x))) := rfl

/-- The actual coordinate permutation in the exterior chart of a static
switch before making a global smooth extension. -/
def cut : Equiv.Perm (ℝ × V) :=
  (Equiv.refl ℝ).prodShear (fun h ↦ if h ≤ 1/2 then Equiv.refl V else B.perm (level (2-h)))

theorem cut_apply (h : ℝ) (x : V) :
    cut B (h,x) = (h,(if h ≤ 1/2 then Equiv.refl V else B.perm (level (2-h))) x) := rfl

def sheet (K : Set V) : Set (ℝ × V) := Icc (1/3) (2/3) ×ˢ K

/-- The global diffeomorphism agrees with the cut chart at every point
outside the middle third of the chosen filled body. -/
theorem agrees_off_sheet (start : L.perm 0 = Equiv.refl V) (finish : L.perm 1 = B.perm 1)
    {K : Set V} (fixed : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∉ K, L.perm t x = x) :
    EqOn (extension B L) (cut B) (sheet K)ᶜ := by
  rintro ⟨h,x⟩ hx
  rw [cut_apply,extension_apply]
  by_cases hl : h ≤ 1/3
  · rw [level_left hl, level_right (by linarith : 2/3 ≤ 2-h), start,
      ite_eq_left (by linarith : h ≤ 1/2),Equiv.apply_symm_apply]
  by_cases hh : 2/3 ≤ h
  · rw [level_right hh,finish,Equiv.symm_apply_apply,ite_eq_right (by linarith : ¬h ≤ 1/2)]
  have hk : x ∉ K := fun he ↦ hx ⟨⟨(lt_of_not_ge hl).le,(lt_of_not_ge hh).le⟩,he⟩
  have hb : B.perm 1 x = x := finish ▸ fixed 1 (by simp) x hk
  rw [level_right (by linarith : 2/3 ≤ 2-h),Equiv.apply_symm_apply, fixed _ (level_mem _) _ hk]
  split_ifs <;> simp [hb]

theorem agrees_near (start : L.perm 0 = Equiv.refl V) (finish : L.perm 1 = B.perm 1)
    {K : Set V} (hK : IsClosed K) (fixed : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∉ K, L.perm t x = x)
    {z : ℝ × V} (hz : z ∉ sheet K) : (extension B L : (ℝ × V) → ℝ × V) =ᶠ[𝓝 z] cut B := by
  filter_upwards [((isClosed_Icc.prod hK).isOpen_compl.eventually_mem hz)] with p hp
  exact agrees_off_sheet B L start finish fixed hp

theorem compact_support (start : L.perm 0 = Equiv.refl V) (hB₀ : B.perm 0 = Equiv.refl V)
    (finish : L.perm 1 = B.perm 1) {K : Set V}
    (hL : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∉ K, L.perm t x = x)
    (hB : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∉ K, B.perm t x = x) :
    EqOn (extension B L) id (Icc (0:ℝ) 2 ×ˢ K)ᶜ := by
  rintro ⟨h,x⟩ hz
  rw [extension_apply]
  by_cases hx : x ∈ K
  · have hh : h < 0 ∨ 2 < h := by
      by_contra! hstrip
      exact hz ⟨hstrip,hx⟩
    rcases hh with hh | hh
    · rw [level_left (by linarith : h ≤ 1/3),start,level_right (by linarith : 2/3 ≤ 2-h),
        Equiv.apply_symm_apply]
      rfl
    · rw [level_right (by linarith : 2/3 ≤ h),finish,Equiv.symm_apply_apply,
        level_left (by linarith : 2-h ≤ 1/3),hB₀]
      rfl
  · rw [hL _ (level_mem _) _ hx,show (B.perm 1).symm x = x from
      (B.perm 1).symm_apply_eq.mpr (hB 1 (by simp) x hx).symm,hB _ (level_mem _) _ hx]
    rfl

section
variable {X Y : Type*}

/-- A supported endpoint transported through the cut is exactly its
conjugate by any global chart agreeing on its support. -/
theorem conjugate_eq (a : Equiv.Perm X) (e g : X ≃ Y) {P : Set X}
    (ha : ∀ x ∉ P, a x = x) (hg : EqOn g e P) :
    (e.symm.trans a).trans e = (g.symm.trans a).trans g := by
  ext z
  obtain ⟨x,rfl⟩ := e.surjective z
  change e (a (e.symm (e x))) = g (a (g.symm (e x)))
  rw [e.symm_apply_apply]
  by_cases hx : x ∈ P
  · have hax : a x ∈ P := by
      by_contra h
      have he : a x = x := a.injective (ha (a x) h)
      exact h (he.symm ▸ hx)
    rw [← hg hx,g.symm_apply_apply,hg hax]
  · have hy : g.symm (e x) ∉ P := by
      intro hy
      have he : e x = e (g.symm (e x)) := (g.apply_symm_apply _).symm.trans (hg hy)
      exact hx (e.injective he ▸ hy)
    rw [ha x hx,ha _ hy,g.apply_symm_apply]

end

/-- Transporting a monodromy of a disjoint moving body across the static
cut gives its conjugate by one global diffeomorphism. -/
theorem conjugate_cut (start : L.perm 0 = Equiv.refl V) (finish : L.perm 1 = B.perm 1)
    {K : Set V} (fixed : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∉ K, L.perm t x = x)
    {P : Set (ℝ × V)} (hP : Disjoint P (sheet K))
    (a : Equiv.Perm (ℝ × V)) (ha : ∀ x ∉ P, a x = x) :
    ((cut B).symm.trans a).trans (cut B) =
      ((extension B L).toEquiv.symm.trans a).trans (extension B L).toEquiv :=
  conjugate_eq a (cut B) (extension B L).toEquiv ha
    (fun _ hx ↦ agrees_off_sheet B L start finish fixed (Set.disjoint_left.mp hP hx))

end
end Submission.Lib.StaticSurgeryCoordinates
