import Submission.Obl.hs304_reduced_stage_chain.PointLocalization

set_option autoImplicit false

namespace Submission.Obl.hs304_reduced_stage_chain

noncomputable section

variable {A B C Q P K : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [AddCommGroup Q] [AddCommGroup P] [AddCommGroup K]

theorem exact_of_pointwise_right (f : A →+ B) (g : B →+ C) (h : B →+ C)
    (hg : Function.Exact f g) (heq : ∀ x, h x = g x) : Function.Exact f h := by
  intro x
  rw [heq]
  exact hg x

theorem bijective_of_pointwise_eq (f g : A →+ B) (heq : ∀ x, f x = g x)
    (hg : Function.Bijective g) : Function.Bijective f := by
  have hfg : f = g := DFunLike.ext _ _ heq
  rw [hfg]
  exact hg

/-- A displayed equivalence of the domain retains surjectivity of the
same class map. -/
theorem surjective_of_equivalence_factor (f : A →+ B) (e : A ≃+ C) (g : C →+ B)
    (h : ∀ x, f x = g (e x)) (hg : Function.Surjective g) : Function.Surjective f := by
  intro b
  obtain ⟨c, hc⟩ := hg b
  exact ⟨e.symm c, by simpa only [h, e.apply_symm_apply] using hc⟩

/-- Taking an injective augmentation of the next map preserves the
boundary kernel, including a separately specified equal composite. -/
theorem exact_of_injective_augmentation (δ : Q →+ A) (i : A →+ B)
    (p : A →+ P) (a : B →+ P) (hi : Function.Exact δ i)
    (ha : Function.Injective a) (h : ∀ x, p x = a (i x)) : Function.Exact δ p := by
  intro x
  have hz : p x = 0 ↔ i x = 0 := by
    rw [h]
    exact ⟨fun hx => ha (hx.trans a.map_zero.symm), fun hx => by rw [hx, map_zero]⟩
  exact hz.trans (hi x)

/-- A point section with exactly the same image as the supported
subcategory may replace it in the exact quotient row. -/
theorem exact_point_of_generated_equivalence (f : A →+ B) (q : B →+ Q)
    (e : A ≃+ C) (i : C →+ B) (s : P →+ B) (t : P →+ C)
    (hf : ∀ x, f x = i (e x)) (hs : ∀ x, i (t x) = s x)
    (ht : Function.Surjective t) (hex : Function.Exact f q) : Function.Exact s q := by
  intro b
  constructor
  · intro hb
    obtain ⟨a, ha⟩ := (hex b).mp hb
    obtain ⟨p, hp⟩ := ht (e a)
    exact ⟨p, (hs p).symm.trans ((congrArg i hp).trans ((hf a).symm.trans ha))⟩
  · rintro ⟨p, rfl⟩
    have he : f (e.symm (t p)) = s p := by rw [hf, e.apply_symm_apply, hs]
    rw [← he]
    exact hex.apply_apply_eq_zero _

/-- A vanishing boundary makes its preceding exact quotient map onto. -/
theorem surjective_of_zero_boundary (q : B →+ Q) (δ : Q →+ A)
    (e : A ≃+ C) (hex : Function.Exact q δ) (hδ : ∀ x, e (δ x) = 0) :
    Function.Surjective q :=
  fun x => (hex x).mp (e.injective ((hδ x).trans e.map_zero.symm))

end
end Submission.Obl.hs304_reduced_stage_chain
