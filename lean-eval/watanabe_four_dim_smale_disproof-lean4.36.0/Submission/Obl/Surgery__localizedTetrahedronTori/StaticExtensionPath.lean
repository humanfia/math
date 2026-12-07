import Submission.Lib.StaticSurgeryCoordinates

/-! Smooth ambient paths to the global extensions of stationary cut
coordinates. Each time slice is injective throughout four-space, so the
same path moves both ends of a configuration edge through distinct pairs. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.StaticExtensionPath

open Submission.Lib.StaticSurgeryCoordinates
open scoped ContDiff Manifold

noncomputable section

variable {V X Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def times (A : Motion V) (s : ℝ) : Motion V where
  perm t := A.perm (s*t)
  smooth := A.smooth.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)
  smooth_inv := A.smooth_inv.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)

def path (B L : Motion V) (s : ℝ) := extension (times B s) (times L s)

def motion (B L : Motion V) : Motion (ℝ × V) where
  perm s := (path B L s).toEquiv
  smooth := by
    let H (p : ℝ × (ℝ × V)) := p.2.1
    let U (p : ℝ × (ℝ × V)) := p.1 * level (2-H p)
    let D (p : ℝ × (ℝ × V)) := p.1 * level (H p)
    have hh : ContDiff ℝ ∞ H := contDiff_fst.comp contDiff_snd
    have hu : ContDiff ℝ ∞ U := contDiff_fst.mul (smooth_level.comp (contDiff_const.sub hh))
    have hd : ContDiff ℝ ∞ D := contDiff_fst.mul (smooth_level.comp hh)
    have l := L.smooth.comp (hd.prodMk (contDiff_snd.comp contDiff_snd))
    have b := B.smooth_inv.comp ((contDiff_fst.mul (contDiff_const (c := (1:ℝ)))).prodMk l)
    exact hh.prodMk (B.smooth.comp (hu.prodMk b))
  smooth_inv := by
    let H (p : ℝ × (ℝ × V)) := p.2.1
    let U (p : ℝ × (ℝ × V)) := p.1 * level (2-H p)
    let D (p : ℝ × (ℝ × V)) := p.1 * level (H p)
    have hh : ContDiff ℝ ∞ H := contDiff_fst.comp contDiff_snd
    have hu : ContDiff ℝ ∞ U := contDiff_fst.mul (smooth_level.comp (contDiff_const.sub hh))
    have hd : ContDiff ℝ ∞ D := contDiff_fst.mul (smooth_level.comp hh)
    have u := B.smooth_inv.comp (hu.prodMk (contDiff_snd.comp contDiff_snd))
    have b := B.smooth.comp ((contDiff_fst.mul (contDiff_const (c := (1:ℝ)))).prodMk u)
    exact hh.prodMk (L.smooth_inv.comp (hd.prodMk b))

theorem start {B L : Motion V} (hb : B.perm 0 = Equiv.refl V) (hl : L.perm 0 = Equiv.refl V) :
    (motion B L).perm 0 = Equiv.refl _ := by
  ext ⟨h,x⟩ : 1
  change (h,B.perm (0*level (2-h)) ((B.perm (0*1)).symm (L.perm (0*level h) x))) = (h,x)
  simp [hb,hl]

theorem finish (B L : Motion V) : (motion B L).perm 1 = (extension B L).toEquiv := by
  ext ⟨h,x⟩ : 1
  change (h,B.perm (1*level (2-h)) ((B.perm (1*1)).symm (L.perm (1*level h) x))) = _
  simp only [one_mul]
  rfl

/-- Forward and return paths run at the same speed. Their common end
then cancels at every speed above the suspended slab. -/
theorem same_supported (B : Motion V) (h₀ : B.perm 0 = Equiv.refl V)
    {K : Set V} (hB : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x ∉ K, B.perm t x = x)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) {p : ℝ × V}
    (hp : p ∉ Set.Icc (0:ℝ) 2 ×ˢ K) : path B B s p = p := by
  have hs₀ : (times B s).perm 0 = Equiv.refl V := by
    change B.perm (s*0) = _
    simpa using h₀
  have hsB (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) (x : V) (hx : x ∉ K) :
      (times B s).perm t x = x :=
    hB (s*t) ⟨mul_nonneg hs.1 ht.1, (mul_le_mul_of_nonneg_right hs.2 ht.1).trans
      (by simpa only [one_mul] using ht.2)⟩ x hx
  exact compact_support (times B s) (times B s) hs₀ hs₀ rfl hsB hsB hp

def transport (g : X ≃ₘ[ℝ] Y) (A : Motion X) : Motion Y where
  perm s := (g.toEquiv.symm.trans (A.perm s)).trans g.toEquiv
  smooth := g.contDiff.comp (A.smooth.comp (contDiff_fst.prodMk (g.symm.contDiff.comp contDiff_snd)))
  smooth_inv := g.contDiff.comp (A.smooth_inv.comp (contDiff_fst.prodMk (g.symm.contDiff.comp contDiff_snd)))

theorem transport_start (g : X ≃ₘ[ℝ] Y) {A : Motion X} (h : A.perm 0 = Equiv.refl X) :
    (transport g A).perm 0 = Equiv.refl Y := by
  ext x
  change g (A.perm 0 (g.symm x)) = x
  rw [h,Equiv.refl_apply,Diffeomorph.apply_symm_apply]

def compose (A B : Motion X) : Motion X where
  perm s := (A.perm s).trans (B.perm s)
  smooth := B.smooth.comp (contDiff_fst.prodMk A.smooth)
  smooth_inv := A.smooth_inv.comp (contDiff_fst.prodMk B.smooth_inv)

theorem compose_start {A B : Motion X} (ha : A.perm 0 = Equiv.refl X) (hb : B.perm 0 = Equiv.refl X) :
    (compose A B).perm 0 = Equiv.refl _ := by
  change (A.perm 0).trans (B.perm 0) = _
  rw [ha,hb]
  rfl

theorem finish_near (g : (ℝ × V) ≃ₘ[ℝ] Y) {B L : Motion V}
    (hl : L.perm 0 = Equiv.refl V) (hf : L.perm 1 = B.perm 1)
    {K : Set V} (hK : IsClosed K) (fixed : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x ∉ K, L.perm t x = x)
    {y : Y} (hy : g.symm y ∉ sheet K) :
    (transport g (motion B L)).perm 1 =ᶠ[nhds y] fun v ↦ g (cut B (g.symm v)) := by
  have H := (agrees_near B L hl hf hK fixed hy).comp_tendsto (g.symm.continuous.continuousAt (x := y))
  filter_upwards [H] with z hz
  change g ((motion B L).perm 1 (g.symm z)) = _
  rw [finish]
  exact congrArg g hz

end
end Submission.Obl.Surgery__localizedTetrahedronTori.StaticExtensionPath
