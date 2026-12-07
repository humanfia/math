import Submission.Obl.SphereFlow__Blowup__shi_controlled_slices.Flow

set_option backward.isDefEq.respectTransparency false

open Bundle Set
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__Blowup__shi_controlled_slices

/-- An ordered orthonormal pair can occupy any two distinct slots of an orthonormal basis. -/
theorem orthonormal_basis_pair {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hc : Module.finrank ℝ V = Fintype.card ι) (i₀ i₁ : ι) (hi : i₀ ≠ i₁)
    (v w : V) (hv : inner ℝ v v = 1) (hw : inner ℝ w w = 1) (hvw : inner ℝ v w = 0) :
    ∃ e : OrthonormalBasis ι ℝ V, e i₀ = v ∧ e i₁ = w := by
  let f : ι → V := fun i => if i = i₀ then v else w
  have horth : Orthonormal ℝ (({i₀, i₁} : Set ι).domRestrict f) := by
    apply orthonormal_iff_ite.mpr
    rintro ⟨i, hi'⟩ ⟨j, hj'⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi' hj'
    have hwv : inner ℝ w v = 0 := by rw [real_inner_comm, hvw]
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;>
      simp only [Set.domRestrict, f, if_pos rfl, if_neg hi, if_neg (Ne.symm hi),
        Subtype.mk.injEq, hv, hw, hvw, hwv] <;> simp [hi, Ne.symm hi]
  obtain ⟨e, he⟩ := horth.exists_orthonormalBasis_extension_of_card_eq hc
  refine ⟨e, ?_, ?_⟩
  · simpa [f] using he i₀ (by simp)
  · simpa [f, Ne.symm hi] using he i₁ (by simp)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [I.Boundaryless] [T2Space M]

/-- Extend an orthonormal tangent pair to a full frame of global smooth test fields. -/
theorem smooth_frame_pair (g : RiemannianMetric (TangentSpace I : M → Type _)) (x : M)
    (i₀ i₁ : Fin (Module.finrank ℝ E)) (hi : i₀ ≠ i₁)
    (v w : TangentSpace I x) (hv : g.inner x v v = 1) (hw : g.inner x w w = 1)
    (hvw : g.inner x v w = 0) :
    ∃ e : Fin (Module.finrank ℝ E) → (y : M) → TangentSpace I y,
      (∀ i, ContMDiff I I.tangent ∞ (fun y => TotalSpace.mk' E y (e i y))) ∧
      (∀ i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0) ∧
      e i₀ x = v ∧ e i₁ x = w := by
  classical
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  obtain ⟨f, hf₀, hf₁⟩ := orthonormal_basis_pair
    (V := TangentSpace I x) (ι := Fin (Module.finrank ℝ E)) (by rw [Fintype.card_fin]; rfl) i₀ i₁ hi v w hv hw hvw
  choose e he heq using fun i => Submission.Seed.SphereBridge.exists_smooth_vectorField_eq (I := I) (f i)
  refine ⟨e, he, ?_, (heq i₀).trans hf₀, (heq i₁).trans hf₁⟩
  intro i j
  rw [heq i, heq j]
  exact orthonormal_iff_ite.mp f.orthonormal i j

/-- Keep the two given global fields themselves in the completed pointwise frame. -/
theorem smooth_frame_fields_pair
    (g : RiemannianMetric (TangentSpace I : M → Type _)) (x : M)
    (i₀ i₁ : Fin (Module.finrank ℝ E)) (hi : i₀ ≠ i₁)
    (X Y : (y : M) → TangentSpace I y)
    (hX : ContMDiff I I.tangent ∞ (fun y => TotalSpace.mk' E y (X y)))
    (hY : ContMDiff I I.tangent ∞ (fun y => TotalSpace.mk' E y (Y y)))
    (hXX : g.inner x (X x) (X x) = 1) (hYY : g.inner x (Y x) (Y x) = 1)
    (hXY : g.inner x (X x) (Y x) = 0) :
    ∃ e : Fin (Module.finrank ℝ E) → (y : M) → TangentSpace I y,
      (∀ i, ContMDiff I I.tangent ∞ (fun y => TotalSpace.mk' E y (e i y))) ∧
      (∀ i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0) ∧
      e i₀ = X ∧ e i₁ = Y := by
  classical
  obtain ⟨e, he, heON, he₀, he₁⟩ := smooth_frame_pair g x i₀ i₁ hi (X x) (Y x) hXX hYY hXY
  let f : Fin (Module.finrank ℝ E) → (y : M) → TangentSpace I y :=
    fun i => if i = i₀ then X else if i = i₁ then Y else e i
  have hval (i) : f i x = e i x := by
    dsimp only [f]
    split_ifs with h₀ h₁
    · subst i; exact he₀.symm
    · subst i; exact he₁.symm
    · rfl
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro i
    dsimp only [f]
    split_ifs <;> first | exact hX | exact hY | exact he i
  · intro i j
    rw [hval i, hval j]
    exact heON i j
  · simp [f]
  · simp [f, Ne.symm hi]

end Submission.Obl.SphereFlow__Blowup__shi_controlled_slices
