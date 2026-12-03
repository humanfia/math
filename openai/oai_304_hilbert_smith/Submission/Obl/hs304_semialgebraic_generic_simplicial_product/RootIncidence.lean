import Mathlib

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_generic_simplicial_product

open Set Filter Topology

noncomputable section

/-- A continuous selection among finitely many distinct continuous sheets
keeps its label on a neighborhood of each parameter. -/
theorem eventually_eq_sheet_of_continuous_choice
    {B Y ι : Type*} [TopologicalSpace B] [TopologicalSpace Y] [T2Space Y]
    [Finite ι] (r : ι → C(B, Y)) (hr : ∀ b, Function.Injective (fun i => r i b))
    (g : C(B, Y)) (hg : ∀ b, ∃ i, g b = r i b)
    (b : B) (i : ι) (hb : g b = r i b) :
    ∀ᶠ c in 𝓝 b, g c = r i c := by
  have hne (j : ι) : ∀ᶠ c in 𝓝 b, j ≠ i → g c ≠ r j c := by
    by_cases hji : j = i
    · exact Filter.Eventually.of_forall fun _ h => (h hji).elim
    · have hbj : g b ≠ r j b := by
        rw [hb]
        exact (hr b).ne (Ne.symm hji)
      have hsep : ∀ᶠ c in 𝓝 b, g c ≠ r j c :=
        (isOpen_ne_fun g.continuous (r j).continuous).mem_nhds hbj
      exact hsep.mono fun _ h _ => h
  filter_upwards [Filter.eventually_all.mpr hne] with c hc
  obtain ⟨j, hj⟩ := hg c
  by_cases hji : j = i
  · simpa only [hji] using hj
  · exact (hc j hji hj).elim

/-- Equality between a continuous selection and one separated finite sheet
is locally constant, including at points where they disagree. -/
theorem locally_constant_sheet_matching
    {B Y ι : Type*} [TopologicalSpace B] [TopologicalSpace Y] [T2Space Y]
    [Finite ι] (r : ι → C(B, Y)) (hr : ∀ b, Function.Injective (fun i => r i b))
    (g : C(B, Y)) (hg : ∀ b, ∃ i, g b = r i b) (i : ι) :
    IsLocallyConstant (fun b => g b = r i b) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro b
  by_cases hb : g b = r i b
  · filter_upwards [eventually_eq_sheet_of_continuous_choice r hr g hg b i hb] with c hc
    exact propext ⟨fun _ => hb, fun _ => hc⟩
  · filter_upwards [(isOpen_ne_fun g.continuous (r i).continuous).mem_nhds hb] with c hc
    exact propext ⟨fun h => (hc h).elim, fun h => (hb h).elim⟩

/-- If a subfamily locally has finite continuous root lists, its incidence
with each distinct global sheet is locally constant. The local subfamily
lists need not be ordered or pairwise distinct. -/
theorem locally_constant_root_incidence
    {B Y : Type*} [TopologicalSpace B] [TopologicalSpace Y] [T2Space Y]
    (n : ℕ) (r : Fin n → C(B, Y))
    (hr : ∀ b, Function.Injective (fun i => r i b)) (R : B → Set Y)
    (hsub : ∀ b t, t ∈ R b → ∃ i, r i b = t)
    (hR : ∀ b : B, ∃ U : TopologicalSpace.Opens B, b ∈ U ∧
      ∃ (m : ℕ) (s : Fin m → C(U, Y)),
        ∀ (u : U) (t : Y), t ∈ R u.val ↔ ∃ k, s k u = t)
    (i : Fin n) : IsLocallyConstant (fun b => r i b ∈ R b) := by
  classical
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro b
  obtain ⟨U, hb, m, s, hs⟩ := hR b
  let rU : Fin n → C(U, Y) := fun j =>
    (r j).comp ⟨Subtype.val, continuous_subtype_val⟩
  have hrU (u : U) : Function.Injective (fun j => rU j u) := hr u.val
  have hsU (k : Fin m) (u : U) : ∃ j, s k u = rU j u := by
    obtain ⟨j, hj⟩ := hsub u.val (s k u) ((hs u (s k u)).mpr ⟨k, rfl⟩)
    exact ⟨j, hj.symm⟩
  have hlocal : IsLocallyConstant (fun u : U => r i u.val ∈ R u.val) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro u
    have heq (k : Fin m) : ∀ᶠ v in 𝓝 u,
        (s k v = rU i v) = (s k u = rU i u) :=
      (locally_constant_sheet_matching rU hrU (s k) (hsU k) i).eventually_eq u
    filter_upwards [Filter.eventually_all.mpr heq] with v hv
    apply propext
    rw [hs, hs]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, Eq.mp (hv k) hk⟩
    · rintro ⟨k, hk⟩
      exact ⟨k, Eq.mpr (hv k) hk⟩
  obtain ⟨W, hW, hbW, hconst⟩ := hlocal.exists_open ⟨b, hb⟩
  refine ⟨Subtype.val '' W, U.isOpen.isOpenMap_subtype_val _ hW,
    ⟨⟨b, hb⟩, hbW, rfl⟩, ?_⟩
  rintro c ⟨u, hu, rfl⟩
  exact hconst u hu

/-- On a preconnected parameter base, each locally continuous root subfamily
is a fixed subset of the labels of any finite distinct exhaustive family. -/
theorem exists_constant_root_incidence
    {B Y : Type*} [TopologicalSpace B] [PreconnectedSpace B]
    [TopologicalSpace Y] [T2Space Y]
    (n : ℕ) (r : Fin n → C(B, Y))
    (hr : ∀ b, Function.Injective (fun i => r i b)) (R : B → Set Y)
    (hsub : ∀ b t, t ∈ R b → ∃ i, r i b = t)
    (hR : ∀ b : B, ∃ U : TopologicalSpace.Opens B, b ∈ U ∧
      ∃ (m : ℕ) (s : Fin m → C(U, Y)),
        ∀ (u : U) (t : Y), t ∈ R u.val ↔ ∃ k, s k u = t)
    (b₀ : B) :
    ∃ J : Set (Fin n), ∀ b t, t ∈ R b ↔ ∃ i ∈ J, t = r i b := by
  have hinc (b : B) (i : Fin n) : r i b ∈ R b ↔ r i b₀ ∈ R b₀ := by
    exact Iff.of_eq ((locally_constant_root_incidence n r hr R hsub hR i).apply_eq_of_preconnectedSpace b b₀)
  refine ⟨{i | r i b₀ ∈ R b₀}, ?_⟩
  intro b t
  constructor
  · intro ht
    obtain ⟨i, hi⟩ := hsub b t ht
    exact ⟨i, (hinc b i).mp (hi.symm ▸ ht), hi.symm⟩
  · rintro ⟨i, hi, rfl⟩
    exact (hinc b i).mpr hi

end

end Submission.Obl.hs304_semialgebraic_generic_simplicial_product
