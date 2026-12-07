import Submission.Port.RealIrreducible
import Submission.Obl.antiquadratic_petal_reflection_extension.Basic

open Complex Set Metric Filter Topology
open scoped ComplexConjugate

namespace Submission.Obl.antiquadratic_petal_reflection_extension

namespace Bihol

noncomputable def ofInj {P : Set ℂ} (hP : IsOpen P) (f : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f P) (hi : InjOn f P) : Bihol P (f '' P) := by
  have hd : ∀ z ∈ P, deriv f z ≠ 0 :=
    fun z hz => deriv_ne_zero_of_inj hP hf.differentiableOn hi hz
  have ho : IsOpenMap (P.domRestrict f) := by
    intro V hV
    have hVo : IsOpen (Subtype.val '' V) := hP.isOpenEmbedding_subtypeVal.isOpenMap _ hV
    have he : (P.domRestrict f) '' V = f '' (Subtype.val '' V) := by
      rw [image_image]; rfl
    rw [he]
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨w, hw, rfl⟩
    have hwP : w ∈ P := by rcases hw with ⟨w, _, rfl⟩; exact w.property
    rw [← (hf w hwP).hasStrictDerivAt.map_nhds_eq (hd w hwP)]
    exact image_mem_map (hVo.mem_nhds hw)
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict (hi.toPartialEquiv f P)
    hf.continuousOn ho hP
  have he : AnalyticOnNhd ℂ (fun z => e.symm z) e.target := by
    apply DifferentiableOn.analyticOnNhd _ e.open_target
    intro z hz
    exact (e.hasStrictDerivAt_symm hz (hd _ (e.symm.mapsTo hz))
      (hf _ (e.symm.mapsTo hz)).hasStrictDerivAt).hasDerivAt.differentiableAt.differentiableWithinAt
  exact ofOPH e hf he

end Bihol

/-- The square-root transform of a univalent map fixing zero. -/
lemma sqrt_transform {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f D)
    (hi : InjOn f D) (h0 : f 0 = 0) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g D ∧ InjOn g D ∧
      (∀ z ∈ D, g z ^ 2 = f (z ^ 2)) ∧
      g '' D = {w : ℂ | w ^ 2 ∈ f '' D} := by
  have hs : AnalyticOnNhd ℂ (dslope f 0) D :=
    ((differentiableOn_dslope (isOpen_ball.mem_nhds zero_mem_D)).mpr
      hf.differentiableOn).analyticOnNhd isOpen_ball
  have hsne : ∀ z ∈ D, dslope f 0 z ≠ 0 := by
    intro z hz
    by_cases h : z = 0
    · subst z
      simpa using deriv_ne_zero_of_inj isOpen_ball hf.differentiableOn hi zero_mem_D
    · have hfz : f z ≠ 0 := by
        intro hh
        exact h (hi hz zero_mem_D (hh.trans h0.symm))
      simpa [dslope_of_ne _ h, slope_def_field, h0, h] using div_ne_zero hfz h
  obtain ⟨h, hha, hh⟩ := exists_sqrt_disc hs hsne
  let g : ℂ → ℂ := fun z => z * h (z ^ 2)
  have hg : AnalyticOnNhd ℂ g D := by
    intro z hz
    exact analyticAt_id.mul ((hha _ (sq_mem_D hz)).comp (f := fun w : ℂ => w ^ 2) (analyticAt_id.pow 2))
  have hsq : ∀ z ∈ D, g z ^ 2 = f (z ^ 2) := by
    intro z hz
    dsimp [g]
    rw [mul_pow, hh _ (sq_mem_D hz)]
    simpa [h0, smul_eq_mul] using sub_smul_dslope f 0 (z ^ 2)
  have hneg : ∀ z, g (-z) = -g z := by intro z; simp [g]
  have hzero : ∀ z ∈ D, g z = 0 → z = 0 := by
    intro z hz he
    have hff : f (z ^ 2) = f 0 := by rw [← hsq z hz, he, h0]; simp
    simpa using hi (sq_mem_D hz) zero_mem_D hff
  have hinj : InjOn g D := by
    intro z hz w hw he
    have hh' : z ^ 2 = w ^ 2 := hi (sq_mem_D hz) (sq_mem_D hw)
      (by rw [← hsq z hz, ← hsq w hw, he])
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh' with hzw | hzw
    · exact hzw
    · have he0 : g w = 0 := by rw [hzw, hneg] at he; linear_combination -he / 2
      rw [hzero w hw he0] at hzw ⊢
      simpa using hzw
  refine ⟨g, hg, hinj, hsq, ?_⟩
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z ^ 2, sq_mem_D hz, (hsq z hz).symm⟩
  · rintro ⟨t, ht, htw⟩
    obtain ⟨z, hzt⟩ := IsAlgClosed.exists_eq_mul_self t
    have hzt' : z ^ 2 = t := by simpa [pow_two] using hzt.symm
    have hz : z ∈ D := mem_D_of_sq (hzt' ▸ ht)
    have hh' : g z ^ 2 = w ^ 2 := by rw [hsq z hz, hzt', htw]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh' with he | he
    · exact ⟨z, hz, he⟩
    · exact ⟨-z, by simpa [mem_ball_zero_iff] using hz, by rw [hneg, he, neg_neg]⟩

end Submission.Obl.antiquadratic_petal_reflection_extension
