import Submission.Obl.SphereFlow__Blowup__shi_controlled_slices.Frames
import Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization

set_option backward.isDefEq.respectTransparency false

open Bundle Set
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__Blowup__shi_controlled_slices

open Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [I.Boundaryless] [T2Space M]

/-- An absolute sectional curvature value realized on two global smooth fields. -/
def SectionalValue (g : RiemannianMetric (TangentSpace I : M → Type _))
    (D : CovariantDerivative I E (TangentSpace I : M → Type _)) (r : ℝ) : Prop :=
  ∃ x : M, ∃ X Y : (y : M) → TangentSpace I y,
    ContMDiff I I.tangent ∞ (fun y => TotalSpace.mk' E y (X y)) ∧
    ContMDiff I I.tangent ∞ (fun y => TotalSpace.mk' E y (Y y)) ∧
    g.inner x (X x) (X x) = 1 ∧ g.inner x (Y x) (Y x) = 1 ∧
    g.inner x (X x) (Y x) = 0 ∧
    |g.inner x (LeanEval.Geometry.SphereTheorem.curv D X Y Y x) (X x)| = r

/-- All sectional curvature values on a closed time interval form a compact set. -/
theorem isCompact_sectional_values [CompactSpace M]
    (hn : 2 ≤ Module.finrank ℝ E)
    (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) (T : ℝ)
    (hg : MetricTests g (Ico 0 T)) (hD : ConnectionTests g D (Ico 0 T))
    (hev : RicciTests g D (Ico 0 T))
    {s : ℝ} (hs : 0 < s) (hsT : s < T) :
    IsCompact {r : ℝ | ∃ t ∈ Icc (0 : ℝ) s, SectionalValue (g t) (D t) r} := by
  classical
  obtain ⟨K, hK, u, P, hu, _, _, hrange⟩ :=
    Submission.SphereFlow.Hamilton.curvature_diffusion_realization g D T hD hg hev s hs hsT
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let i₀ : Fin (Module.finrank ℝ E) := ⟨0, by omega⟩
  let i₁ : Fin (Module.finrank ℝ E) := ⟨1, by omega⟩
  have hi : i₀ ≠ i₁ := by intro h; have := congrArg Fin.val h; simp [i₀, i₁] at this
  let f : ℝ × K → ℝ := fun p => |u p.1 p.2 i₀ i₁ i₀ i₁|
  have hf : ContinuousOn f (Icc (0 : ℝ) s ×ˢ univ) :=
    (continuousOn_pi.mp (continuousOn_pi.mp (continuousOn_pi.mp (continuousOn_pi.mp hu i₀) i₁) i₀) i₁).abs
  have hrange : f '' (Icc (0 : ℝ) s ×ˢ univ) =
      {r : ℝ | ∃ t ∈ Icc (0 : ℝ) s, SectionalValue (g t) (D t) r} := by
    ext r
    constructor
    · rintro ⟨⟨t, z⟩, ht, rfl⟩
      have hz : u t z ∈ Set.range (u t) := ⟨z, rfl⟩
      rw [hrange t ht.1] at hz
      obtain ⟨e, he, x, heON, heq⟩ := hz
      refine ⟨t, ht.1, x, e i₀, e i₁, he i₀, he i₁, ?_, ?_, ?_, ?_⟩
      · simpa using heON i₀ i₀
      · simpa using heON i₁ i₁
      · simpa [hi] using heON i₀ i₁
      · change |(g t).inner x (LeanEval.Geometry.SphereTheorem.curv (D t) (e i₀) (e i₁) (e i₁) x)
          (e i₀ x)| = |u t z i₀ i₁ i₀ i₁|
        exact congrArg abs (congrFun (congrFun (congrFun (congrFun heq i₀) i₁) i₀) i₁)
    · rintro ⟨t, ht, x, X, Y, hX, hY, hXX, hYY, hXY, heq⟩
      obtain ⟨e, he, heON, he₀, he₁⟩ := smooth_frame_fields_pair (g t) x i₀ i₁ hi
        X Y hX hY hXX hYY hXY
      have hmem : (fun i j k l => (g t).inner x
          (LeanEval.Geometry.SphereTheorem.curv (D t) (e i) (e j) (e l) x) (e k x)) ∈
          Set.range (u t) := by
        rw [hrange t ht]
        exact ⟨e, he, x, heON, rfl⟩
      obtain ⟨z, hz⟩ := hmem
      refine ⟨(t, z), ⟨ht, Set.mem_univ _⟩, ?_⟩
      dsimp only [f]
      simp only [hz, he₀, he₁]
      exact heq
  rw [← hrange]
  exact (isCompact_Icc.prod isCompact_univ).image_of_continuousOn hf

/-- An unbounded family with compact ranges on proper closed intervals has large attained records. -/
theorem arbitrarily_large_records (T : ℝ) (V : ℝ → ℝ → Prop)
    (hcomp : ∀ s : ℝ, 0 < s → s < T → IsCompact {r : ℝ | ∃ t ∈ Icc (0 : ℝ) s, V t r})
    (hlarge : ∀ A : ℝ, ∃ t ∈ Ico (0 : ℝ) T, ∃ r, V t r ∧ A < r) (B : ℝ) :
    ∃ t ∈ Ioo (0 : ℝ) T, ∃ b : ℝ, 0 < b ∧ B ≤ b ∧ 0 < t - 1 / b ∧ V t b ∧
      ∀ s ∈ Icc (0 : ℝ) t, ∀ r, V s r → r ≤ b := by
  obtain ⟨t₀, ht₀, _, _, _⟩ := hlarge 0
  have hT : 0 < T := ht₀.1.trans_lt ht₀.2
  let δ := T / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hδT : δ < T := by dsimp [δ]; linarith
  obtain ⟨A, hA⟩ := (hcomp δ hδ hδT).bddAbove
  obtain ⟨s₀, hs₀, r₀, hr₀, hlarge₀⟩ := hlarge (max B (max A (max (1 / δ) 1)))
  let s := (s₀ + T) / 2
  have hs : 0 < s := by dsimp [s]; linarith [hs₀.1, hs₀.2]
  have hsT : s < T := by dsimp [s]; linarith [hs₀.2]
  have hs₀s : s₀ ≤ s := by dsimp [s]; linarith [hs₀.2]
  obtain ⟨b, hbmem, hbmax⟩ := (hcomp s hs hsT).exists_isGreatest
    ⟨r₀, s₀, ⟨hs₀.1, hs₀s⟩, hr₀⟩
  have hrb : r₀ ≤ b := hbmax ⟨s₀, ⟨hs₀.1, hs₀s⟩, hr₀⟩
  have hBb : B < b := (le_max_left _ _).trans_lt (hlarge₀.trans_le hrb)
  have hAb : A < b := (le_trans (le_max_left _ _) (le_max_right _ _)).trans_lt
    (hlarge₀.trans_le hrb)
  have hδb : 1 / δ < b := (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _))).trans_lt (hlarge₀.trans_le hrb)
  have h1b : 1 < b := (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _))).trans_lt (hlarge₀.trans_le hrb)
  have hb : 0 < b := lt_trans zero_lt_one h1b
  obtain ⟨t, ht, hVt⟩ := hbmem
  have hδt : δ < t := by
    by_contra hh
    have hbA := hA ⟨t, ⟨ht.1, le_of_not_gt hh⟩, hVt⟩
    exact (not_le_of_gt hAb) hbA
  have hinv : 1 / b < δ := by
    apply (div_lt_iff₀ hb).mpr
    have hh := (div_lt_iff₀ hδ).mp hδb
    nlinarith
  refine ⟨t, ⟨hδ.trans hδt, ht.2.trans_lt hsT⟩, b, hb, hBb.le, by linarith, hVt, ?_⟩
  intro r hr v hv
  exact hbmax ⟨r, ⟨hr.1, hr.2.trans ht.2⟩, hv⟩

end Submission.Obl.SphereFlow__Blowup__shi_controlled_slices
