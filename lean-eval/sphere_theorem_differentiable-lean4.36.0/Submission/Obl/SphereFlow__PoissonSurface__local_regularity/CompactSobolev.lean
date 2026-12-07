import Submission.Obl.SphereFlow__PoissonSurface__local_regularity.WeakCalculus

open Set MeasureTheory

namespace Submission.Obl.SphereFlow__PoissonSurface__local_regularity

open Submission.Obl.SphereFlow__SurfaceParabolic__short_time

/-- Compactly supported L2 functions with coordinate weak derivatives through order n. -/
def CompactSobolev : ℕ → (R2 → ℝ) → Prop
  | 0, f => MemLp f 2 volume ∧ HasCompactSupport f
  | n + 1, f => (MemLp f 2 volume ∧ HasCompactSupport f) ∧
      ∀ i : Fin 2, ∃ g : R2 → ℝ, HasWeakPartial f g i ∧ CompactSobolev n g

theorem CompactSobolev.memLp {n : ℕ} {f : R2 → ℝ} (h : CompactSobolev n f) :
    MemLp f 2 volume := by
  cases n with
  | zero => exact h.1
  | succ n => exact h.1.1

theorem CompactSobolev.support {n : ℕ} {f : R2 → ℝ} (h : CompactSobolev n f) :
    HasCompactSupport f := by
  cases n with
  | zero => exact h.2
  | succ n => exact h.1.2

theorem CompactSobolev.locallyIntegrable {n : ℕ} {f : R2 → ℝ} (h : CompactSobolev n f) :
    LocallyIntegrable f volume := h.memLp.locallyIntegrable (by norm_num)

theorem CompactSobolev.lower {n : ℕ} {f : R2 → ℝ} (h : CompactSobolev (n+1) f) :
    CompactSobolev n f := by
  induction n generalizing f with
  | zero => exact h.1
  | succ n ih =>
    refine ⟨h.1, fun i => ?_⟩
    obtain ⟨g, hg, hgS⟩ := h.2 i
    exact ⟨g, hg, ih hgS⟩

theorem CompactSobolev.mono {m n : ℕ} {f : R2 → ℝ} (h : CompactSobolev n f)
    (hmn : m ≤ n) : CompactSobolev m f := by
  induction hmn with
  | refl => exact h
  | step hmn ih => exact ih h.lower

theorem CompactSobolev.congr {n : ℕ} {f g : R2 → ℝ} (h : CompactSobolev n f)
    (heq : f =ᵐ[volume] g) (hgc : HasCompactSupport g) : CompactSobolev n g := by
  cases n with
  | zero => exact ⟨h.1.ae_eq heq, hgc⟩
  | succ n =>
    refine ⟨⟨h.memLp.ae_eq heq, hgc⟩, fun i => ?_⟩
    obtain ⟨h', hh', hh'S⟩ := h.2 i
    exact ⟨h', hh'.congr heq (Filter.EventuallyEq.refl _ _), hh'S⟩

theorem CompactSobolev.partial {n : ℕ} {f g : R2 → ℝ} {i : Fin 2}
    (h : CompactSobolev (n+1) f) (hg : HasWeakPartial f g i)
    (hgL : LocallyIntegrable g volume) (hgc : HasCompactSupport g) : CompactSobolev n g := by
  obtain ⟨g', hg', hg'S⟩ := h.2 i
  exact hg'S.congr (hg'.unique hg hg'S.locallyIntegrable hgL) hgc

theorem CompactSobolev.zero (n : ℕ) : CompactSobolev n (0 : R2 → ℝ) := by
  induction n with
  | zero => exact ⟨MemLp.zero, HasCompactSupport.zero⟩
  | succ n ih => exact ⟨⟨MemLp.zero, HasCompactSupport.zero⟩, fun i => ⟨0, HasWeakPartial.zero i, ih⟩⟩

theorem CompactSobolev.add {n : ℕ} {f g : R2 → ℝ}
    (hf : CompactSobolev n f) (hg : CompactSobolev n g) :
    CompactSobolev n (fun x => f x + g x) := by
  induction n generalizing f g with
  | zero => exact ⟨hf.memLp.add hg.memLp, hf.support.add hg.support⟩
  | succ n ih =>
    refine ⟨⟨hf.memLp.add hg.memLp, hf.support.add hg.support⟩, fun i => ?_⟩
    obtain ⟨f', hf', hf'S⟩ := hf.2 i
    obtain ⟨g', hg', hg'S⟩ := hg.2 i
    exact ⟨fun x => f' x + g' x, hf'.add hg' hf.locallyIntegrable hf'S.locallyIntegrable
      hg.locallyIntegrable hg'S.locallyIntegrable, ih hf'S hg'S⟩

theorem CompactSobolev.neg {n : ℕ} {f : R2 → ℝ} (hf : CompactSobolev n f) :
    CompactSobolev n (fun x => -f x) := by
  induction n generalizing f with
  | zero => exact ⟨hf.memLp.neg, hf.support.neg⟩
  | succ n ih =>
    refine ⟨⟨hf.memLp.neg, hf.support.neg⟩, fun i => ?_⟩
    obtain ⟨g, hg, hgS⟩ := hf.2 i
    exact ⟨fun x => -g x, hg.neg, ih hgS⟩

theorem CompactSobolev.sub {n : ℕ} {f g : R2 → ℝ}
    (hf : CompactSobolev n f) (hg : CompactSobolev n g) :
    CompactSobolev n (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem CompactSobolev.sum {ι : Type*} (s : Finset ι) {n : ℕ} {f : ι → R2 → ℝ}
    (hf : ∀ i ∈ s, CompactSobolev n (f i)) : CompactSobolev n (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    convert CompactSobolev.zero n using 1
    funext x
    simp
  | @insert a s has ih =>
    simpa only [Finset.sum_insert has] using
      (hf a (Finset.mem_insert_self a s)).add (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem CompactSobolev.mul_smooth {n : ℕ} {f a : R2 → ℝ}
    (hf : CompactSobolev n f) (ha : ContDiff ℝ (⊤ : ℕ∞) a) :
    CompactSobolev n (fun x => a x * f x) := by
  induction n generalizing f a with
  | zero => exact ⟨memLp_smooth_mul_compact ha.continuous hf.memLp hf.support, hf.support.mul_left⟩
  | succ n ih =>
    refine ⟨⟨memLp_smooth_mul_compact ha.continuous hf.memLp hf.support, hf.support.mul_left⟩,
      fun i => ?_⟩
    obtain ⟨g, hg, hgS⟩ := hf.2 i
    exact ⟨fun x => pderiv i a x * f x + a x * g x,
      hg.mul_smooth hf.locallyIntegrable hgS.locallyIntegrable ha,
      (ih hf.lower (pderiv_smooth ha i)).add (ih hgS ha)⟩

theorem CompactSobolev.smooth {f : R2 → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f) (n : ℕ) : CompactSobolev n f := by
  induction n generalizing f with
  | zero => exact ⟨hf.continuous.memLp_of_hasCompactSupport hfc, hfc⟩
  | succ n ih =>
    exact ⟨⟨hf.continuous.memLp_of_hasCompactSupport hfc, hfc⟩,
      fun i => ⟨pderiv i f, HasWeakPartial.smooth hf hfc i,
        ih (pderiv_smooth hf i) (pderiv_support hfc i)⟩⟩

end Submission.Obl.SphereFlow__PoissonSurface__local_regularity
