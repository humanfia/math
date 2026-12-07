import Submission.Obl.Piccirillo__handleChartsWithPrescribedZeroTubes.Rotations

namespace Submission.Obl.Piccirillo__handleChartsWithPrescribedZeroTubes

open Function Set Filter Quaternion Topology
open Submission.Obl.Piccirillo__existsZeroFraming
open scoped Topology ContinuousMap unitInterval

noncomputable section

/-- A continuous family of nonzero quaternionic intertwiners. -/
structure Bridge {X : Type*} [TopologicalSpace X] (a b : X → ℍ) where
  val : C(X, ℍ)
  ne : ∀ x, val x ≠ 0
  acts : ∀ x, val x * a x = b x * val x

namespace Bridge

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {a b c : X → ℍ}

def refl (a : X → ℍ) : Bridge a a := ⟨1,fun _ => one_ne_zero,fun _ => by simp⟩

def comp (v : Bridge b c) (u : Bridge a b) : Bridge a c :=
  ⟨v.val * u.val, fun x => mul_ne_zero (v.ne x) (u.ne x), fun x => by
    change (v.val x * u.val x) * _ = _ * (v.val x * u.val x)
    rw [mul_assoc,u.acts,← mul_assoc,v.acts,mul_assoc]⟩

def inv (u : Bridge a b) : Bridge b a :=
  ⟨⟨fun x => (u.val x)⁻¹, u.val.continuous.inv₀ u.ne⟩, fun x => inv_ne_zero (u.ne x), fun x => by
    change (u.val x)⁻¹ * b x = a x * (u.val x)⁻¹
    apply mul_left_cancel₀ (u.ne x)
    rw [mul_inv_cancel_left₀ (u.ne x),← mul_assoc,u.acts,mul_assoc,mul_inv_cancel₀ (u.ne x),mul_one]⟩

def pull (u : Bridge a b) (f : C(Y,X)) : Bridge (a ∘ f) (b ∘ f) :=
  ⟨u.val.comp f,fun y => u.ne (f y),fun y => u.acts (f y)⟩

/-- Propagate a bridge at time zero along a pair of paths, keeping the identity
where the two paths coincide. -/
theorem propagate [CompactSpace X] (U V : C(I × X,ℍ))
    (hu : ∀ z, U z * U z = -1) (hv : ∀ z, V z * V z = -1)
    (b : Bridge (fun x => U (0,x)) (fun x => V (0,x))) :
    ∃ e : Bridge (fun x => U (1,x)) (fun x => V (1,x)),
      ∀ x, (∀ s, U (s,x) = V (s,x)) → b.val x = 1 → e.val x = 1 := by
  let W (z : I × (X ⊕ X)) := Sum.elim (fun x => U (z.1,x)) (fun x => V (z.1,x)) z.2
  have hw : Continuous W := by
    rw [continuous_iff_continuousAt]
    rintro ⟨s,x|x⟩
    · let φ : I × X → I × (X ⊕ X) := Prod.map (id : I → I) (Sum.inl (β := X))
      have m : IsOpenEmbedding φ := IsOpenEmbedding.id.prodMap IsOpenEmbedding.inl
      exact (m.continuousAt_iff (x := (s,x))).mp U.continuous.continuousAt
    · let φ : I × X → I × (X ⊕ X) := Prod.map (id : I → I) (Sum.inr (α := X))
      have m : IsOpenEmbedding φ := IsOpenEmbedding.id.prodMap IsOpenEmbedding.inr
      exact (m.continuousAt_iff (x := (s,x))).mp V.continuous.continuousAt
  obtain ⟨P,hP,hc,-⟩ := rotor_transport ⟨W,hw⟩ (by rintro ⟨s,x|x⟩; exact hu _; exact hv _)
  let A : Bridge (fun x => U (0,x)) (fun x => U (1,x)) :=
    ⟨P.comp ⟨_, continuous_inl⟩, fun x => (hP (.inl x)).1, fun x => (hP (.inl x)).2⟩
  let B : Bridge (fun x => V (0,x)) (fun x => V (1,x)) :=
    ⟨P.comp ⟨_, continuous_inr⟩, fun x => (hP (.inr x)).1, fun x => (hP (.inr x)).2⟩
  refine ⟨B.comp (b.comp A.inv), fun x he hb => ?_⟩
  change P (.inr x) * (b.val x * (P (.inl x))⁻¹) = 1
  rw [hb,one_mul, hc (.inr x) (.inl x) (fun s => (he s).symm),mul_inv_cancel₀ (hP _).1]

end Bridge

/-- Two complex fields differ by a continuous logarithmic factor. -/
def LogRatio {X : Type*} [TopologicalSpace X] (f g : X → ℂ) : Prop :=
  ∃ q : C(X,ℂ), ∀ x, f x = (q x).exp * g x

namespace LogRatio

variable {X : Type*} [TopologicalSpace X] {a b c : X → ℂ}

theorem refl (f : X → ℂ) : LogRatio f f :=
  ⟨0, fun x => by simp⟩

theorem trans (h : LogRatio a b) (k : LogRatio b c) : LogRatio a c := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := k
  exact ⟨u+v, fun x => by rw [hu,hv,ContinuousMap.add_apply,Complex.exp_add,mul_assoc]⟩

theorem symm (h : LogRatio a b) : LogRatio b a := by
  obtain ⟨u,hu⟩ := h
  exact ⟨-u,fun x => by rw [hu, ContinuousMap.neg_apply,Complex.exp_neg,
    inv_mul_cancel_left₀ (Complex.exp_ne_zero _)]⟩

theorem of_homotopy [CompactSpace X] (H : C(I × X,ℂ)) (hn : ∀ z, H z ≠ 0) :
    LogRatio (fun x => H (0,x)) (fun x => H (1,x)) := by
  let R (s t : I) := LogRatio (fun x => H (s,x)) (fun x => H (t,x))
  apply isPreconnected_univ.induction₂ R _ (fun _ _ _ _ _ _ => trans) (fun _ _ _ _ => symm)
    (mem_univ (0:I)) (mem_univ (1:I))
  intro s _
  let Q (z : I × X) := H (s,z.2) / H z
  have cs : Continuous Q := (H.continuous.comp (continuous_const.prodMk continuous_snd)).div
    H.continuous hn
  have good : ∀ᶠ t in 𝓝 s, ∀ x : X, Q (t,x) ∈ Complex.slitPlane := by
    have e := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := s)
      (P := fun t (x : X) => Q (t,x) ∈ Complex.slitPlane) (fun x _ =>
        cs.continuousAt.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds (by
          simp [Q,hn (s,x)])))
    exact e.mono (fun _ h x => h x trivial)
  filter_upwards [good.filter_mono nhdsWithin_le_nhds] with t ht
  have cq := (cs.comp (f := fun x => (t,x)) (continuous_const.prodMk continuous_id)).clog ht
  refine ⟨⟨_,cq⟩, fun x => ?_⟩
  change H (s,x) = (Q (t,x)).log.exp * H (t,x)
  rw [Complex.exp_log (Complex.slitPlane_ne_zero (ht x)), div_mul_cancel₀ _ (hn _)]

end LogRatio
end
end Submission.Obl.Piccirillo__handleChartsWithPrescribedZeroTubes

