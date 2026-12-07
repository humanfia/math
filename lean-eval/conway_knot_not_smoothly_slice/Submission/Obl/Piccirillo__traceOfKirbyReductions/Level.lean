import Submission.Obl.Piccirillo__traceOfKirbyReductions.Radial

namespace Submission.Obl.Piccirillo__traceOfKirbyReductions

open Set Metric LeanEval.KnotTheory

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]

/-- Radially straighten a positive level of a continuous, positively homogeneous
function. The support fits in a ball proportional to the level, and every line
where the function already equals the norm remains stationary. -/
theorem straighten_level (e : R3 ≃ₜ E) (G : E → ℝ) (cont : Continuous G)
    (pos : ∀ x ≠ 0, 0 < G x) (hom : ∀ (a : ℝ), 0 < a → ∀ x, G (a • x) = a * G x) :
    ∃ M : ℝ, 1 < M ∧ ∀ k : ℝ, 0 < k → ∃ Φ : TopAmbientIsotopy,
      (∀ x : E, G x = k → Φ.H 1 (e.symm x) = e.symm ((k / ‖x‖) • x)) ∧
      ∀ t (x : E), M*k ≤ ‖x‖ ∨ G x = ‖x‖ → Φ.H t (e.symm x) = e.symm x := by
  have Gzero : G 0 = 0 := by
    have h := hom 2 (by norm_num) 0
    simp only [smul_zero] at h
    linarith
  let R (x : E) := ‖x‖ / G x
  have Rc : ContinuousOn R ({0}ᶜ : Set E) :=
    continuous_norm.continuousOn.div cont.continuousOn (fun x hx => (pos x hx).ne')
  have Rp (x : E) (hx : x ≠ 0) : 0 < R x := div_pos (norm_pos_iff.mpr hx) (pos x hx)
  have Rh (a : ℝ) (ha : 0 < a) (x : E) : R (a • x) = R x := by
    simp only [R,norm_smul,Real.norm_of_nonneg ha.le,hom a ha]
    exact mul_div_mul_left _ _ ha.ne'
  let S := sphere (0 : E) 1
  have Sn : S.Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  have off (x : E) (hx : x ∈ S) : x ≠ 0 := by
    rintro rfl
    simp [S] at hx
  have Sc := Rc.mono (show S ⊆ {0}ᶜ from fun x hx => off x hx)
  obtain ⟨x₀,h₀,lower⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn Sn Sc
  obtain ⟨x₁,h₁,upper⟩ := (isCompact_sphere (0 : E) 1).exists_isMaxOn Sn Sc
  let l := min 1 (R x₀) / 2
  let u := max 1 (R x₁) + 1
  have lpos : 0 < l := half_pos (lt_min zero_lt_one (Rp _ (off _ h₀)))
  have ll : l < min 1 (R x₀) := by dsimp [l] at *; linarith only [lpos]
  have uu : max 1 (R x₁) < u := by dsimp [u]; linarith
  have l1 := ll.trans_le (min_le_left ..)
  have u1 := (le_max_left ..).trans_lt uu
  have bounds (x : E) (hx : x ≠ 0) : R x ∈ Ioo l u := by
    have hn := norm_pos_iff.mpr hx
    have hS : ‖x‖⁻¹ • x ∈ S := by
      change ‖x‖⁻¹ • x ∈ sphere 0 1
      simp [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hn.le),hn.ne']
    have he := Rh ‖x‖⁻¹ (inv_pos.mpr hn) x
    rw [← he]
    exact ⟨(ll.trans_le (min_le_right ..)).trans_le (lower hS),
      (upper hS).trans_lt ((le_max_right ..).trans_lt uu)⟩
  refine ⟨u,u1,?_⟩
  intro k hk
  let c : RayRadius E (l*k) (u*k) := {
    value := fun x => R x * k
    cont := Rc.mul continuousOn_const
    bounds := fun x hx => ⟨mul_lt_mul_of_pos_right (bounds x hx).1 hk,
      mul_lt_mul_of_pos_right (bounds x hx).2 hk⟩
    uniform_ray := fun a ha x => by rw [Rh a ha] }
  let d : RayRadius E (l*k) (u*k) := {
    value := fun _ => k
    cont := continuousOn_const
    bounds := fun _ _ => by
      simpa using And.intro (mul_lt_mul_of_pos_right l1 hk) (mul_lt_mul_of_pos_right u1 hk)
    uniform_ray := fun _ _ _ => rfl }
  obtain ⟨Φ,move,fixed⟩ := radial_isotopy e (mul_pos lpos hk) c d
  refine ⟨Φ,?_,?_⟩
  · intro x he
    have hx : x ≠ 0 := fun h => hk.ne' (he.symm.trans (h ▸ Gzero))
    apply move x _ hx
    change ‖x‖ = ‖x‖ / G x * k
    rw [he,div_mul_cancel₀ _ hk.ne']
  · intro t x h
    apply fixed
    rcases h with h | h
    · exact Or.inr (Or.inl h)
    by_cases hx : x = 0
    · exact Or.inl (by simpa [hx] using (mul_pos lpos hk).le)
    · exact Or.inr (Or.inr (by simp [c,d,R,h,norm_ne_zero_iff.mpr hx]))

end
end Submission.Obl.Piccirillo__traceOfKirbyReductions
