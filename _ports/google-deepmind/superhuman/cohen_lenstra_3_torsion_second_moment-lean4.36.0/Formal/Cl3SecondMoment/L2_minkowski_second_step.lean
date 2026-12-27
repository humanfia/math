/-
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Mathlib
import Formal.Cl3SecondMoment.D_lattice_geom
import Formal.Cl3SecondMoment.L2_succ_minima_attained

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma countable_subgroup_of_discrete {m : ℕ}
    (Γ : Submodule ℤ (Fin m → ℝ)) [DiscreteTopology Γ] :
    Countable Γ.toAddSubgroup := by
  have : DiscreteTopology Γ.toAddSubgroup := ‹DiscreteTopology Γ›
  exact countable_of_Lindelof_of_discrete

open MeasureTheory in
private lemma volume_fundamentalDomain_lt_top {d : ℕ}
    (Λ : Submodule ℤ (Fin d → ℝ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (F : Set (Fin d → ℝ))
    (hF : IsAddFundamentalDomain Λ.toAddSubgroup F volume) :
    volume F < ⊤ := by
  have hpos : 0 < ZLattice.covolume Λ volume :=
    ZLattice.covolume_pos Λ volume
  rw [ZLattice.covolume_eq_measure_fundamentalDomain Λ volume hF] at hpos
  exact lt_top_iff_ne_top.mpr fun htop => by
    simp [Measure.real_def, htop] at hpos

open scoped Pointwise in
private lemma image2_add_eq_iUnion_vadd {m : ℕ}
    (Γ : Submodule ℤ (Fin m → ℝ)) (A : Set (Fin m → ℝ)) :
    Set.image2 (fun x y => x + y) A (Γ : Set (Fin m → ℝ)) =
      ⋃ g : Γ.toAddSubgroup, g +ᵥ A := by
  ext z
  simp only [Set.mem_image2, SetLike.mem_coe, Set.mem_iUnion, Set.mem_vadd_set]
  constructor
  · rintro ⟨a, ha, ℓ, hℓ, rfl⟩
    exact ⟨⟨ℓ, hℓ⟩, a, ha, add_comm ℓ a⟩
  · rintro ⟨⟨ℓ, hℓ⟩, a, ha, rfl⟩
    exact ⟨a, ha, ℓ, hℓ, add_comm a ℓ⟩

open scoped Pointwise in
private lemma subgroup_vadd_eq {m : ℕ} {Γ : Submodule ℤ (Fin m → ℝ)}
    (g : Γ.toAddSubgroup) (S : Set (Fin m → ℝ)) :
    g +ᵥ S = (g : Fin m → ℝ) +ᵥ S := by
  ext x
  simp [Set.mem_vadd_set, AddSubgroup.vadd_def]

open MeasureTheory in
open scoped Pointwise in
private lemma nullMeasurableSet_vadd {m : ℕ} {S : Set (Fin m → ℝ)}
    (hS : NullMeasurableSet S volume) (c : Fin m → ℝ) :
    NullMeasurableSet (c +ᵥ S) volume := by
  have hpre : c +ᵥ S = (fun x : Fin m → ℝ => (-c) + x) ⁻¹' S := by
    ext x
    simp [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  rw [hpre]
  exact hS.preimage (measurePreserving_add_left volume (-c)).quasiMeasurePreserving

open MeasureTheory in
open scoped Pointwise in
private lemma nullMeasurableSet_subgroup_vadd {m : ℕ} {Γ : Submodule ℤ (Fin m → ℝ)}
    {S : Set (Fin m → ℝ)} (hS : NullMeasurableSet S volume) (g : Γ.toAddSubgroup) :
    NullMeasurableSet (g +ᵥ S) volume := by
  rw [subgroup_vadd_eq]
  exact nullMeasurableSet_vadd hS (g : Fin m → ℝ)

open MeasureTheory in
open scoped Pointwise in
private lemma volume_vadd_inter {m : ℕ} (S T : Set (Fin m → ℝ)) (c : Fin m → ℝ) :
    volume ((c +ᵥ S) ∩ T) = volume (S ∩ ((-c) +ᵥ T)) := by
  have hpre : (c +ᵥ S) ∩ T = (fun x : Fin m → ℝ => (-c) + x) ⁻¹' (S ∩ ((-c) +ᵥ T)) := by
    ext x
    simp [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  rw [hpre]
  exact (measurePreserving_add_left volume (-c)).measure_preimage_emb
    (measurableEmbedding_addLeft (-c)) (S ∩ ((-c) +ᵥ T))

open MeasureTheory in
open scoped Pointwise in
private lemma volume_subgroup_vadd_inter {m : ℕ} {Γ : Submodule ℤ (Fin m → ℝ)}
    (S T : Set (Fin m → ℝ)) (g : Γ.toAddSubgroup) :
    volume ((g +ᵥ S) ∩ T) = volume (S ∩ ((-g) +ᵥ T)) := by
  rw [subgroup_vadd_eq, subgroup_vadd_eq, AddSubgroup.coe_neg]
  exact volume_vadd_inter S T (g : Fin m → ℝ)

open MeasureTheory in
open scoped Pointwise in
private lemma isAddFundamentalDomain_vadd {m : ℕ}
    (Γ : Submodule ℤ (Fin m → ℝ)) {F : Set (Fin m → ℝ)}
    (hF : IsAddFundamentalDomain Γ.toAddSubgroup F volume) (c : Fin m → ℝ) :
    IsAddFundamentalDomain Γ.toAddSubgroup (c +ᵥ F) volume where
  nullMeasurableSet := nullMeasurableSet_vadd hF.nullMeasurableSet c
  ae_covers := by
    have h := (measurePreserving_add_left volume (-c)).quasiMeasurePreserving.ae hF.ae_covers
    refine h.mono fun x hx => ?_
    rcases hx with ⟨g, hg⟩
    refine ⟨g, ?_⟩
    rw [Set.mem_vadd_set_iff_neg_vadd_mem]
    change (-c) + ((g : Fin m → ℝ) + x) ∈ F
    rw [add_left_comm]
    exact hg
  aedisjoint := by
    intro g₁ g₂ hne
    change volume ((g₁ +ᵥ (c +ᵥ F)) ∩ (g₂ +ᵥ (c +ᵥ F))) = 0
    have heq : (g₁ +ᵥ (c +ᵥ F)) ∩ (g₂ +ᵥ (c +ᵥ F)) =
        c +ᵥ ((g₁ +ᵥ F) ∩ (g₂ +ᵥ F)) := by
      ext x
      simp only [Set.mem_inter_iff, subgroup_vadd_eq, Set.mem_vadd_set_iff_neg_vadd_mem,
        vadd_eq_add]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨by rwa [add_left_comm] at h1, by rwa [add_left_comm] at h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by rwa [add_left_comm], by rwa [add_left_comm]⟩
    rw [heq]
    have hpre : c +ᵥ ((g₁ +ᵥ F) ∩ (g₂ +ᵥ F)) =
        (fun x : Fin m → ℝ => (-c) + x) ⁻¹' ((g₁ +ᵥ F) ∩ (g₂ +ᵥ F)) := by
      ext x
      simp [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
    rw [hpre, (measurePreserving_add_left volume (-c)).measure_preimage_emb
      (measurableEmbedding_addLeft (-c))]
    exact hF.aedisjoint hne

open MeasureTheory in
open scoped Pointwise in
private lemma measure_eq_tsum_of_isAddFundamentalDomain {m : ℕ}
    (Γ : Submodule ℤ (Fin m → ℝ)) [Countable Γ.toAddSubgroup]
    {F : Set (Fin m → ℝ)} (hF : IsAddFundamentalDomain Γ.toAddSubgroup F volume)
    {S : Set (Fin m → ℝ)} (hS : NullMeasurableSet S volume) :
    volume S = ∑' g : Γ.toAddSubgroup, volume (S ∩ (g +ᵥ F)) := by
  have hcov : (S : Set (Fin m → ℝ)) =ᵐ[volume] ⋃ g : Γ.toAddSubgroup, S ∩ (g +ᵥ F) := by
    refine hF.ae_covers.mono fun x hx => ?_
    rcases hx with ⟨g, hg⟩
    constructor
    · intro hxS
      refine Set.mem_iUnion.mpr ⟨-g, hxS, ?_⟩
      simpa [Set.mem_vadd_set_iff_neg_vadd_mem] using hg
    · intro hU
      rcases Set.mem_iUnion.mp hU with ⟨g', hxS, _⟩
      exact hxS
  have hdisj : Pairwise
      (Function.onFun (AEDisjoint volume) fun g : Γ.toAddSubgroup => S ∩ (g +ᵥ F)) :=
    fun _ _ hne => (hF.aedisjoint hne).mono Set.inter_subset_right Set.inter_subset_right
  have hmeas : ∀ g : Γ.toAddSubgroup, NullMeasurableSet (S ∩ (g +ᵥ F)) volume :=
    fun g => hS.inter (nullMeasurableSet_subgroup_vadd hF.nullMeasurableSet g)
  rw [measure_congr hcov, measure_iUnion₀ hdisj hmeas]

open MeasureTheory in
open scoped Pointwise in
private lemma measure_inter_eq_of_isAddFundamentalDomain {m : ℕ}
    (Γ : Submodule ℤ (Fin m → ℝ)) [Countable Γ.toAddSubgroup]
    {F₁ F₂ : Set (Fin m → ℝ)}
    (hF₁ : IsAddFundamentalDomain Γ.toAddSubgroup F₁ volume)
    (hF₂ : IsAddFundamentalDomain Γ.toAddSubgroup F₂ volume)
    {E : Set (Fin m → ℝ)} (hE : NullMeasurableSet E volume)
    (hE_inv : ∀ g : Γ.toAddSubgroup, g +ᵥ E = E) :
    volume (F₁ ∩ E) = volume (F₂ ∩ E) := by
  calc volume (F₁ ∩ E)
      = ∑' g : Γ.toAddSubgroup, volume ((F₁ ∩ E) ∩ (g +ᵥ F₂)) :=
          measure_eq_tsum_of_isAddFundamentalDomain Γ hF₂ (hF₁.nullMeasurableSet.inter hE)
    _ = ∑' g : Γ.toAddSubgroup, volume ((F₂ ∩ E) ∩ ((-g) +ᵥ F₁)) := by
          refine tsum_congr fun g => ?_
          rw [Set.inter_comm (F₁ ∩ E), volume_subgroup_vadd_inter]
          have hinter : (-g) +ᵥ (F₁ ∩ E) = ((-g) +ᵥ F₁) ∩ ((-g) +ᵥ E) := by
            ext x; simp [Set.mem_vadd_set_iff_neg_vadd_mem]
          rw [hinter, hE_inv (-g)]
          congr 1; ext x; simp only [Set.mem_inter_iff]; tauto
    _ = ∑' g : Γ.toAddSubgroup, volume ((F₂ ∩ E) ∩ (g +ᵥ F₁)) :=
          Equiv.tsum_eq (Equiv.neg Γ.toAddSubgroup) (fun g => volume ((F₂ ∩ E) ∩ (g +ᵥ F₁)))
    _ = volume (F₂ ∩ E) :=
          (measure_eq_tsum_of_isAddFundamentalDomain Γ hF₁ (hF₂.nullMeasurableSet.inter hE)).symm

open MeasureTheory in
open scoped Pointwise in
private lemma covering_volume_eq {m : ℕ}
    (Γ : Submodule ℤ (Fin m → ℝ)) [Countable Γ.toAddSubgroup]
    {F : Set (Fin m → ℝ)} (hF : IsAddFundamentalDomain Γ.toAddSubgroup F volume)
    {B : Set (Fin m → ℝ)} (hB : NullMeasurableSet B volume)
    (hinj : ∀ x ∈ B, ∀ y ∈ B, x - y ∈ Γ → x = y) :
    volume (F ∩ Set.image2 (fun x y => x + y) B (Γ : Set (Fin m → ℝ))) = volume B := by
  have hunion : F ∩ Set.image2 (fun x y => x + y) B (Γ : Set (Fin m → ℝ)) =
      ⋃ g : Γ.toAddSubgroup, F ∩ (g +ᵥ B) := by
    rw [image2_add_eq_iUnion_vadd, Set.inter_iUnion]
  have hdisj : Pairwise
      (Function.onFun (AEDisjoint volume) fun g : Γ.toAddSubgroup => F ∩ (g +ᵥ B)) := by
    intro g₁ g₂ hne
    refine Disjoint.aedisjoint (Set.disjoint_left.mpr fun x hx₁ hx₂ => hne ?_)
    rcases hx₁.2 with ⟨b₁, hb₁, h1⟩
    rcases hx₂.2 with ⟨b₂, hb₂, h2⟩
    change (g₁ : Fin m → ℝ) + b₁ = x at h1
    change (g₂ : Fin m → ℝ) + b₂ = x at h2
    have hsub : b₁ - b₂ ∈ Γ := by
      have heq : b₁ - b₂ = (g₂ : Fin m → ℝ) - (g₁ : Fin m → ℝ) := by
        have : (g₁ : Fin m → ℝ) + b₁ = (g₂ : Fin m → ℝ) + b₂ := h1.trans h2.symm
        ext i
        have hi := congr_fun this i
        simp only [Pi.add_apply] at hi
        simp only [Pi.sub_apply]
        linarith
      rw [heq]
      exact Γ.sub_mem g₂.2 g₁.2
    have hbeq : b₁ = b₂ := hinj b₁ hb₁ b₂ hb₂ hsub
    subst hbeq
    exact Subtype.ext (add_right_cancel (h1.trans h2.symm))
  have hmeas : ∀ g : Γ.toAddSubgroup, NullMeasurableSet (F ∩ (g +ᵥ B)) volume :=
    fun g => hF.nullMeasurableSet.inter (nullMeasurableSet_subgroup_vadd hB g)
  calc volume (F ∩ Set.image2 (fun x y => x + y) B (Γ : Set (Fin m → ℝ)))
      = ∑' g : Γ.toAddSubgroup, volume (F ∩ (g +ᵥ B)) := by
          rw [hunion, measure_iUnion₀ hdisj hmeas]
    _ = ∑' g : Γ.toAddSubgroup, volume (B ∩ ((-g) +ᵥ F)) := by
          refine tsum_congr fun g => ?_
          rw [Set.inter_comm, volume_subgroup_vadd_inter]
    _ = ∑' g : Γ.toAddSubgroup, volume (B ∩ (g +ᵥ F)) :=
          Equiv.tsum_eq (Equiv.neg Γ.toAddSubgroup) (fun g => volume (B ∩ (g +ᵥ F)))
    _ = volume B :=
          (measure_eq_tsum_of_isAddFundamentalDomain Γ hF hB).symm

open MeasureTheory in
open scoped Pointwise in
private lemma torus_measure_vadd {m : ℕ}
    (Γ : Submodule ℤ (Fin m → ℝ)) [Countable Γ.toAddSubgroup]
    {F : Set (Fin m → ℝ)} (hF : IsAddFundamentalDomain Γ.toAddSubgroup F volume)
    {A : Set (Fin m → ℝ)} (hA : NullMeasurableSet A volume) (c : Fin m → ℝ) :
    volume (F ∩ Set.image2 (fun x y => x + y) (c +ᵥ A) (Γ : Set (Fin m → ℝ))) =
      volume (F ∩ Set.image2 (fun x y => x + y) A (Γ : Set (Fin m → ℝ))) := by
  let E := Set.image2 (fun x y => x + y) A (Γ : Set (Fin m → ℝ))
  have hE_meas : NullMeasurableSet E volume := by
    change NullMeasurableSet (Set.image2 (fun x y => x + y) A (Γ : Set (Fin m → ℝ))) volume
    rw [image2_add_eq_iUnion_vadd]
    exact NullMeasurableSet.iUnion fun g => nullMeasurableSet_subgroup_vadd hA g
  have hE_inv : ∀ g : Γ.toAddSubgroup, g +ᵥ E = E := by
    intro g
    ext x
    simp only [E, Set.mem_vadd_set, Set.mem_image2, SetLike.mem_coe]
    constructor
    · rintro ⟨_, ⟨a, ha, ℓ, hℓ, rfl⟩, rfl⟩
      refine ⟨a, ha, (g : Fin m → ℝ) + ℓ, Γ.add_mem g.2 hℓ, ?_⟩
      change a + ((g : Fin m → ℝ) + ℓ) = (g : Fin m → ℝ) + (a + ℓ)
      abel
    · rintro ⟨a, ha, ℓ, hℓ, rfl⟩
      refine ⟨a + (ℓ - (g : Fin m → ℝ)), ⟨a, ha, ℓ - (g : Fin m → ℝ), Γ.sub_mem hℓ g.2, rfl⟩, ?_⟩
      change (g : Fin m → ℝ) + (a + (ℓ - (g : Fin m → ℝ))) = a + ℓ
      abel
  have hcE : Set.image2 (fun x y => x + y) (c +ᵥ A) (Γ : Set (Fin m → ℝ)) = c +ᵥ E := by
    ext x
    simp only [E, Set.mem_image2, Set.mem_vadd_set, SetLike.mem_coe, vadd_eq_add]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, ℓ, hℓ, rfl⟩
      exact ⟨a + ℓ, ⟨a, ha, ℓ, hℓ, rfl⟩, by abel⟩
    · rintro ⟨_, ⟨a, ha, ℓ, hℓ, rfl⟩, rfl⟩
      exact ⟨c + a, ⟨a, ha, rfl⟩, ℓ, hℓ, by abel⟩
  rw [hcE, Set.inter_comm F (c +ᵥ E), volume_vadd_inter, Set.inter_comm E ((-c) +ᵥ F)]
  exact measure_inter_eq_of_isAddFundamentalDomain Γ
    (isAddFundamentalDomain_vadd Γ hF (-c)) hF hE_meas hE_inv

private lemma mem_smul_open_iff {d : ℕ} {K : Set (Fin d → ℝ)}
    (h_hom : ∀ (c : ℝ) (x : Fin d → ℝ), gaugeNorm K (c • x) = |c| * gaugeNorm K x)
    {u : ℝ} (hu : 0 < u) {x : Fin d → ℝ} :
    x ∈ (fun y : Fin d → ℝ => u • y) '' {y : Fin d → ℝ | gaugeNorm K y < 1} ↔
      gaugeNorm K x < u := by
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [h_hom, abs_of_pos hu]
    nlinarith
  · intro hx
    refine ⟨u⁻¹ • x, ?_, smul_inv_smul₀ hu.ne' x⟩
    rw [h_hom, abs_of_pos (inv_pos.mpr hu)]
    rwa [inv_mul_lt_iff₀ hu, mul_one]

private lemma mem_smul_closed_iff {d : ℕ} {K : Set (Fin d → ℝ)}
    (h_hom : ∀ (c : ℝ) (x : Fin d → ℝ), gaugeNorm K (c • x) = |c| * gaugeNorm K x)
    (hK_eq : K = {y : Fin d → ℝ | gaugeNorm K y ≤ 1})
    {u : ℝ} (hu : 0 < u) {x : Fin d → ℝ} :
    x ∈ (fun y : Fin d → ℝ => u • y) '' K ↔ gaugeNorm K x ≤ u := by
  simp only [Set.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [hK_eq, Set.mem_ofPred_eq] at hy
    rw [h_hom, abs_of_pos hu]
    nlinarith
  · intro hx
    refine ⟨u⁻¹ • x, ?_, smul_inv_smul₀ hu.ne' x⟩
    rw [hK_eq, Set.mem_ofPred_eq, h_hom, abs_of_pos (inv_pos.mpr hu)]
    rwa [inv_mul_le_iff₀ hu, mul_one]

private lemma isOpen_smul_open {d : ℕ} {s : Set (Fin d → ℝ)} (hs : IsOpen s)
    {u : ℝ} (hu : 0 < u) : IsOpen ((fun x : Fin d → ℝ => u • x) '' s) := by
  have h : (fun x : Fin d → ℝ => u • x) '' s = (fun x : Fin d → ℝ => u⁻¹ • x) ⁻¹' s := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rwa [inv_smul_smul₀ hu.ne']
    · intro hx
      exact ⟨u⁻¹ • x, hx, smul_inv_smul₀ hu.ne' x⟩
  rw [h]
  exact hs.preimage (continuous_const_smul u⁻¹)

private lemma succMinima_le_of_finrank {d : ℕ}
    (Λ : Submodule ℤ (Fin d → ℝ)) (K : Set (Fin d → ℝ)) (i : ℕ) {r : ℝ}
    (hr : 0 < r)
    (hdim : i ≤ Module.finrank ℝ
      (Submodule.span ℝ ((Λ : Set (Fin d → ℝ)) ∩ ((fun x : Fin d → ℝ => r • x) '' K)))) :
    succMinima Λ K i ≤ r := by
  unfold succMinima
  exact csInf_le ⟨0, fun ρ hρ => hρ.1.le⟩ ⟨hr, hdim⟩

private lemma succMinima_one_le_gaugeNorm {d : ℕ} (hd : 1 ≤ d)
    (Λ : Submodule ℤ (Fin d → ℝ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (K : Set (Fin d → ℝ)) (hK : IsSymmConvexBody K)
    {y : Fin d → ℝ} (hyΛ : y ∈ Λ) (hy0 : y ≠ 0) :
    succMinima Λ K 1 ≤ gaugeNorm K y := by
  rcases exists_basis_attaining_succMinima Λ K hd hK with
    ⟨⟨_, ⟨hg_nonneg, hg_zero, hg_hom, _⟩, _, hK_eq, _, _, _, _⟩, _, _⟩
  have hr : 0 < gaugeNorm K y :=
    lt_of_le_of_ne (hg_nonneg y) fun h => hy0 ((hg_zero y).mp h.symm)
  refine succMinima_le_of_finrank Λ K 1 hr ?_
  let U := Submodule.span ℝ
    ((Λ : Set (Fin d → ℝ)) ∩ ((fun x : Fin d → ℝ => gaugeNorm K y • x) '' K))
  have hyU : y ∈ U :=
    Submodule.subset_span ⟨hyΛ, (mem_smul_closed_iff hg_hom hK_eq hr).mpr le_rfl⟩
  have hlt : (⊥ : Submodule ℝ (Fin d → ℝ)) < U :=
    lt_of_le_of_ne bot_le fun h => hy0 ((Submodule.mem_bot ℝ).mp (h ▸ hyU))
  have hfin := Submodule.finrank_lt_finrank_of_lt hlt
  simp only [finrank_bot] at hfin
  exact Nat.succ_le_of_lt hfin

private lemma mem_span_prefix_of_gaugeNorm_le {d : ℕ} (hd : 1 ≤ d)
    (Λ : Submodule ℤ (Fin d → ℝ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (K : Set (Fin d → ℝ)) (hK : IsSymmConvexBody K)
    (b : Fin d → (Fin d → ℝ)) (hb_mem : ∀ i : Fin d, b i ∈ Λ)
    (hb_indep : LinearIndependent ℝ b)
    (hb_norm : ∀ i : Fin d, gaugeNorm K (b i) = succMinima Λ K ((i : ℕ) + 1))
    {k : ℕ} (hk2 : 2 ≤ k) (hkd : k ≤ d)
    {r : ℝ} (hr_ge : succMinima Λ K (k - 1) ≤ r) (hr_lt : r < succMinima Λ K k)
    {y : Fin d → ℝ} (hyΛ : y ∈ Λ) (hy_norm : gaugeNorm K y ≤ r) :
    y ∈ Submodule.span ℝ (Set.range fun i : Fin (k - 1) => b ⟨i.1, by omega⟩) := by
  rcases exists_basis_attaining_succMinima Λ K hd hK with
    ⟨⟨_, ⟨_, _, hg_hom, _⟩, _, hK_eq, _, _, _, _⟩, ⟨hν1_pos, hν_mono, _⟩, _⟩
  have hr_pos : 0 < r :=
    lt_of_lt_of_le (lt_of_lt_of_le hν1_pos (hν_mono 1 (k - 1) le_rfl (by omega) (by omega))) hr_ge
  let bV : Fin (k - 1) → (Fin d → ℝ) := fun i => b ⟨i.1, by omega⟩
  let V := Submodule.span ℝ (Set.range bV)
  let U := Submodule.span ℝ
    ((Λ : Set (Fin d → ℝ)) ∩ ((fun x : Fin d → ℝ => r • x) '' K))
  by_contra hyV
  have hVU : V ≤ U := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    refine Submodule.subset_span ⟨hb_mem ⟨i.1, by omega⟩,
      (mem_smul_closed_iff hg_hom hK_eq hr_pos).mpr ?_⟩
    rw [hb_norm ⟨i.1, by omega⟩]
    exact le_trans (hν_mono (i.1 + 1) (k - 1) (by omega) (by omega) (by omega)) hr_ge
  have hyU : y ∈ U :=
    Submodule.subset_span ⟨hyΛ, (mem_smul_closed_iff hg_hom hK_eq hr_pos).mpr hy_norm⟩
  have hlt : V < U :=
    lt_of_le_of_ne hVU fun h => hyV (by change y ∈ V; rw [h]; exact hyU)
  have hbV_indep : LinearIndependent ℝ bV :=
    hb_indep.comp (fun i : Fin (k - 1) => (⟨i.1, by omega⟩ : Fin d))
      (fun i j h => Fin.ext (congrArg (Fin.val : Fin d → ℕ) h))
  have hfinV : Module.finrank ℝ V = k - 1 := by
    rw [finrank_span_eq_card hbV_indep, Fintype.card_fin]
  have hfinU : k ≤ Module.finrank ℝ U := by
    have := Submodule.finrank_lt_finrank_of_lt hlt
    omega
  exact not_le_of_gt hr_lt (succMinima_le_of_finrank Λ K k hr_pos hfinU)

private def splitLinearEquiv {m n d : ℕ} (hmn : m + n = d) :
    ((Fin m → ℝ) × (Fin n → ℝ)) ≃ₗ[ℝ] (Fin d → ℝ) where
  toFun p r := if hr : (r : ℕ) < m then p.1 ⟨r.1, hr⟩ else p.2 ⟨r.1 - m, by omega⟩
  invFun x := (fun i => x ⟨i.1, by omega⟩, fun j => x ⟨m + j.1, by omega⟩)
  left_inv p := by
    ext i
    · simp [i.2]
    · have : ¬ (m + i.1 < m) := by omega
      simp [this]
  right_inv x := by
    ext r
    dsimp only
    split_ifs with hr
    · rfl
    · congr 1; ext; dsimp only; omega
  map_add' p q := by
    ext r
    simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]
    split_ifs <;> rfl
  map_smul' c p := by
    ext r
    simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
    split_ifs <;> rfl

open MeasureTheory in
private lemma volume_preserving_splitLinearEquiv {m n d : ℕ} (hmn : m + n = d) :
    MeasurePreserving (splitLinearEquiv hmn) (volume.prod volume) volume := by
  subst hmn
  have hmeas : Measurable (splitLinearEquiv (m := m) (n := n) rfl) :=
    (splitLinearEquiv rfl).toLinearMap.continuous_of_finiteDimensional.measurable
  refine ⟨hmeas, ?_⟩
  have h_rect : ∀ s : Fin (m + n) → Set ℝ, (∀ i, MeasurableSet (s i)) →
      Measure.map (splitLinearEquiv (m := m) (n := n) rfl) (volume.prod volume) (Set.univ.pi s) =
        ∏ i : Fin (m + n), (volume : Measure ℝ) (s i) := by
    intro s hs
    rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
    have hpre : (splitLinearEquiv (m := m) (n := n) rfl) ⁻¹' (Set.univ.pi s) =
        (Set.univ.pi fun i : Fin m => s (Fin.castAdd n i)) ×ˢ
        (Set.univ.pi fun j : Fin n => s (Fin.natAdd m j)) := by
      ext ⟨v, w⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
      constructor
      · intro h
        refine ⟨fun i => ?_, fun j => ?_⟩
        · have hi := h (Fin.castAdd n i)
          dsimp only [splitLinearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk] at hi
          have hlt : ((Fin.castAdd n i : Fin (m + n)) : ℕ) < m := i.2
          rw [dif_pos hlt] at hi
          exact hi
        · have hj := h (Fin.natAdd m j)
          dsimp only [splitLinearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk] at hj
          have hnlt : ¬ ((Fin.natAdd m j : Fin (m + n)) : ℕ) < m := by
            change ¬ (m + j.1 < m); omega
          rw [dif_neg hnlt] at hj
          have hjeq : (⟨(Fin.natAdd m j).1 - m, by
              have := (Fin.natAdd m j).2; omega⟩ : Fin n) = j := by
            ext; change m + j.1 - m = j.1; omega
          rw [hjeq] at hj
          exact hj
      · rintro ⟨hv, hw⟩ r
        dsimp only [splitLinearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
        split_ifs with hr
        · let i : Fin m := ⟨r.1, hr⟩
          have hreq : Fin.castAdd n i = r := Fin.ext rfl
          have h : v i ∈ s (Fin.castAdd n i) := hv i
          rw [hreq] at h
          exact h
        · let j : Fin n := ⟨r.1 - m, by omega⟩
          have hreq : Fin.natAdd m j = r := by
            ext; change m + (r.1 - m) = r.1; omega
          have h : w j ∈ s (Fin.natAdd m j) := hw j
          rw [hreq] at h
          exact h
    rw [hpre, Measure.prod_prod]
    change (Measure.pi (fun _ : Fin m => (volume : Measure ℝ)))
        (Set.univ.pi fun i : Fin m => s (Fin.castAdd n i)) *
      (Measure.pi (fun _ : Fin n => (volume : Measure ℝ)))
        (Set.univ.pi fun j : Fin n => s (Fin.natAdd m j)) = _
    rw [Measure.pi_pi, Measure.pi_pi, Fin.prod_univ_add]
  change Measure.map (splitLinearEquiv (m := m) (n := n) rfl) (volume.prod volume) =
    Measure.pi (fun _ : Fin (m + n) => (volume : Measure ℝ))
  first | exact (Measure.pi_eq h_rect).symm | exact Measure.pi_eq h_rect

open MeasureTheory in
open scoped Pointwise in
private lemma lintegral_comp_const_smul {n : ℕ} {r : ℝ} (hr : 0 < r)
    {f : (Fin n → ℝ) → ENNReal} (hf : Measurable f) :
    ENNReal.ofReal (r ^ n) * ∫⁻ w : Fin n → ℝ, f (r • w) ∂volume =
      ∫⁻ w : Fin n → ℝ, f w ∂volume := by
  have hmap : Measure.map (fun w : Fin n → ℝ => r • w) volume =
      ENNReal.ofReal (r⁻¹ ^ n) • (volume : Measure (Fin n → ℝ)) := by
    ext s hs
    rw [Measure.map_apply (measurable_const_smul r) hs, Measure.smul_apply, smul_eq_mul]
    have hpre : (fun w : Fin n → ℝ => r • w) ⁻¹' s = r⁻¹ • s := by
      ext w
      simp only [Set.mem_preimage, Set.mem_smul_set]
      constructor
      · intro hw; exact ⟨r • w, hw, inv_smul_smul₀ hr.ne' w⟩
      · rintro ⟨y, hy, rfl⟩; rwa [smul_inv_smul₀ hr.ne']
    rw [hpre, Measure.addHaar_smul, Module.finrank_fin_fun,
        abs_of_pos (pow_pos (inv_pos.mpr hr) n)]
  have hlint : ∫⁻ w : Fin n → ℝ, f (r • w) ∂volume =
      ENNReal.ofReal (r⁻¹ ^ n) * ∫⁻ w : Fin n → ℝ, f w ∂volume := by
    rw [← lintegral_map hf (measurable_const_smul r), hmap, lintegral_smul_measure, smul_eq_mul]
  rw [hlint, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hr.le n), ← mul_pow,
      mul_inv_cancel₀ hr.ne', one_pow, ENNReal.ofReal_one, one_mul]

open MeasureTheory in
private lemma torus_measure_part1 {d : ℕ} (hd : 1 ≤ d)
    (Λ : Submodule ℤ (Fin d → ℝ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (F : Set (Fin d → ℝ))
    (hF : IsAddFundamentalDomain Λ.toAddSubgroup F volume)
    (K : Set (Fin d → ℝ)) (hK : IsSymmConvexBody K) :
    (volume
        (F ∩ Set.image2 (fun x y : Fin d → ℝ => x + y)
          ((fun x : Fin d → ℝ => (succMinima Λ K 1 / 2) • x) ''
            {x : Fin d → ℝ | gaugeNorm K x < 1})
          (Λ : Set (Fin d → ℝ)))).toReal =
      (succMinima Λ K 1 / 2) ^ d *
        (volume {x : Fin d → ℝ | gaugeNorm K x < 1}).toReal := by
  have : Countable Λ.toAddSubgroup := countable_subgroup_of_discrete Λ
  rcases exists_basis_attaining_succMinima Λ K hd hK with
    ⟨⟨_, ⟨_, _, hg_hom, hg_tri⟩, _, _, hK_open_eq, _, _, _⟩, ⟨hν1_pos, _, _⟩, _⟩
  let u₁ : ℝ := succMinima Λ K 1 / 2
  have hu₁_pos : 0 < u₁ := half_pos hν1_pos
  let K_open : Set (Fin d → ℝ) := {x : Fin d → ℝ | gaugeNorm K x < 1}
  have hK_open_isOpen : IsOpen K_open := by
    change IsOpen {x : Fin d → ℝ | gaugeNorm K x < 1}
    rw [hK_open_eq]
    exact isOpen_interior
  let A₁ : Set (Fin d → ℝ) := (fun x : Fin d → ℝ => u₁ • x) '' K_open
  have hA₁_meas : NullMeasurableSet A₁ volume :=
    (isOpen_smul_open hK_open_isOpen hu₁_pos).measurableSet.nullMeasurableSet
  have hA₁_inj : ∀ x ∈ A₁, ∀ y ∈ A₁, x - y ∈ Λ → x = y := by
    intro x hx y hy hxy
    by_contra hne
    have hx' : gaugeNorm K x < u₁ := (mem_smul_open_iff hg_hom hu₁_pos).mp hx
    have hy' : gaugeNorm K y < u₁ := (mem_smul_open_iff hg_hom hu₁_pos).mp hy
    have hneg : gaugeNorm K (-y) = gaugeNorm K y := by
      have := hg_hom (-1) y
      simpa using this
    have hdiff : gaugeNorm K (x - y) < succMinima Λ K 1 := by
      calc gaugeNorm K (x - y)
          = gaugeNorm K (x + -y) := by rw [sub_eq_add_neg]
        _ ≤ gaugeNorm K x + gaugeNorm K (-y) := hg_tri x (-y)
        _ = gaugeNorm K x + gaugeNorm K y := by rw [hneg]
        _ < u₁ + u₁ := add_lt_add hx' hy'
        _ = succMinima Λ K 1 := by ring
    exact not_le_of_gt hdiff (succMinima_one_le_gaugeNorm hd Λ K hK hxy (sub_ne_zero.mpr hne))
  have hcov : volume (F ∩ Set.image2 (fun x y => x + y) A₁ (Λ : Set (Fin d → ℝ))) = volume A₁ :=
    covering_volume_eq Λ hF hA₁_meas hA₁_inj
  have hvol : volume A₁ = ENNReal.ofReal (u₁ ^ d) * volume K_open := by
    change volume ((fun x : Fin d → ℝ => u₁ • x) '' K_open) = _
    have := Measure.addHaar_smul volume u₁ K_open
    rw [Module.finrank_fin_fun, abs_of_pos (pow_pos hu₁_pos d)] at this
    exact this
  change (volume (F ∩ Set.image2 (fun x y => x + y) A₁ (Λ : Set (Fin d → ℝ)))).toReal = _
  rw [hcov, hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hu₁_pos.le d)]

open MeasureTheory in
open scoped Pointwise in
private lemma exists_exact_fundamentalDomain {m : ℕ}
    (Γ : Submodule ℤ (Fin m → ℝ)) [DiscreteTopology Γ] [IsZLattice ℝ Γ] :
    ∃ F_V : Set (Fin m → ℝ),
      MeasurableSet F_V ∧
      IsAddFundamentalDomain Γ.toAddSubgroup F_V volume ∧
      (∀ v : Fin m → ℝ, ∃ ℓ ∈ Γ, v + ℓ ∈ F_V) ∧
      (∀ v₁ ∈ F_V, ∀ v₂ ∈ F_V, v₁ - v₂ ∈ Γ → v₁ = v₂) := by
  have : Module.Free ℤ Γ := ZLattice.module_free ℝ Γ
  have : Module.Finite ℤ Γ := ZLattice.module_finite ℝ Γ
  let bZ := Module.Free.chooseBasis ℤ Γ
  let ι := Module.Free.ChooseBasisIndex ℤ Γ
  have : Fintype ι := Fintype.ofFinite ι
  let bR : Module.Basis ι ℝ (Fin m → ℝ) := bZ.ofZLatticeBasis ℝ
  have hbi : ∀ i : ι, (bZ i : Fin m → ℝ) = bR i := fun i => by
    simp only [bR, Module.Basis.ofZLatticeBasis_apply]
  have hzsmul : ∀ (z : ℤ) (x : Fin m → ℝ), z • x = (z : ℝ) • x := fun z x => by
    ext r; simp [Pi.smul_apply, zsmul_eq_mul, smul_eq_mul]
  have hspan : Submodule.span ℤ (Set.range bR) = Γ := bZ.ofZLatticeBasis_span ℝ
  refine ⟨ZSpan.fundamentalDomain bR, ZSpan.fundamentalDomain_measurableSet bR, ?_, ?_, ?_⟩
  · have hfd := ZSpan.isAddFundamentalDomain bR volume
    rwa [hspan] at hfd
  · intro v
    refine ⟨∑ i : ι, (-⌊bR.repr v i⌋ : ℤ) • (bZ i : Fin m → ℝ), ?_, ?_⟩
    · exact Γ.sum_mem fun i _ => Γ.smul_mem _ (bZ i).2
    · rw [ZSpan.mem_fundamentalDomain]
      intro j
      have hrepr : bR.repr (v + ∑ i : ι, (-⌊bR.repr v i⌋ : ℤ) • (bZ i : Fin m → ℝ)) j =
          bR.repr v j - (⌊bR.repr v j⌋ : ℝ) := by
        rw [map_add, Finsupp.add_apply, map_sum, Finsupp.finsetSum_apply]
        have hsum : ∑ i : ι, bR.repr ((-⌊bR.repr v i⌋ : ℤ) • (bZ i : Fin m → ℝ)) j =
            -(⌊bR.repr v j⌋ : ℝ) := by
          trans ∑ i : ι, (-(⌊bR.repr v i⌋ : ℝ)) * (if i = j then 1 else 0)
          · refine Finset.sum_congr rfl fun i _ => ?_
            rw [hbi i, hzsmul, map_smul, Finsupp.smul_apply, smul_eq_mul,
                bR.repr_self, Finsupp.single_apply, Int.cast_neg]
          · simp
        rw [hsum, sub_eq_add_neg]
      rw [hrepr]
      exact ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩
  · intro v₁ hv₁ v₂ hv₂ hsub
    rw [ZSpan.mem_fundamentalDomain] at hv₁ hv₂
    let x : Γ := ⟨v₁ - v₂, hsub⟩
    have hx_eq : v₁ - v₂ = ∑ i : ι, (bZ.repr x i : ℝ) • bR i := by
      have h1 : x = ∑ i : ι, bZ.repr x i • bZ i := (bZ.sum_repr x).symm
      have h2 := congrArg Subtype.val h1
      change v₁ - v₂ = ((∑ i : ι, bZ.repr x i • bZ i : Γ) : Fin m → ℝ) at h2
      rw [h2, AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change bZ.repr x i • (bZ i : Fin m → ℝ) = _
      rw [hzsmul, hbi i]
    apply bR.repr.injective
    ext j
    have hj : bR.repr v₁ j - bR.repr v₂ j = (bZ.repr x j : ℝ) := by
      rw [← Finsupp.sub_apply, ← map_sub, hx_eq, map_sum, Finsupp.finsetSum_apply]
      trans ∑ i : ι, (bZ.repr x i : ℝ) * (if i = j then 1 else 0)
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul, bR.repr_self, Finsupp.single_apply]
      · simp
    have hlt1 : (bZ.repr x j : ℝ) < 1 := by linarith [(hv₁ j).2, (hv₂ j).1]
    have hgt1 : (-1 : ℝ) < (bZ.repr x j : ℝ) := by linarith [(hv₁ j).1, (hv₂ j).2]
    have hz1 : bZ.repr x j < 1 := by exact_mod_cast hlt1
    have hz2 : -1 < bZ.repr x j := by exact_mod_cast hgt1
    have hz0 : bZ.repr x j = 0 := by omega
    rw [hz0, Int.cast_zero] at hj
    linarith

set_option maxHeartbeats 400000 in
open MeasureTheory in
open scoped Pointwise in
private lemma torus_measure_part2_strict {d : ℕ} (hd : 1 ≤ d)
    (Λ : Submodule ℤ (Fin d → ℝ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (F : Set (Fin d → ℝ))
    (hF : IsAddFundamentalDomain Λ.toAddSubgroup F volume)
    (K : Set (Fin d → ℝ)) (hK : IsSymmConvexBody K)
    (b : Fin d → (Fin d → ℝ)) (hb_mem : ∀ i : Fin d, b i ∈ Λ)
    (hb_indep : LinearIndependent ℝ b)
    (hb_norm : ∀ i : Fin d, gaugeNorm K (b i) = succMinima Λ K ((i : ℕ) + 1))
    (k : ℕ) (hk2 : 2 ≤ k) (hkd : k ≤ d)
    (hν_lt : succMinima Λ K (k - 1) < succMinima Λ K k) :
    (succMinima Λ K k / succMinima Λ K (k - 1)) ^ (d - k + 1) *
      (volume
        (F ∩ Set.image2 (fun x y : Fin d → ℝ => x + y)
          ((fun x : Fin d → ℝ => (succMinima Λ K (k - 1) / 2) • x) ''
            {x : Fin d → ℝ | gaugeNorm K x < 1})
          (Λ : Set (Fin d → ℝ)))).toReal ≤
    (volume
      (F ∩ Set.image2 (fun x y : Fin d → ℝ => x + y)
        ((fun x : Fin d → ℝ => (succMinima Λ K k / 2) • x) ''
          {x : Fin d → ℝ | gaugeNorm K x < 1})
        (Λ : Set (Fin d → ℝ)))).toReal := by
  have : Countable Λ.toAddSubgroup := countable_subgroup_of_discrete Λ
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  rcases exists_basis_attaining_succMinima Λ K hd hK with
    ⟨⟨_, ⟨_, _, hg_hom, hg_tri⟩, _, _, hK_open_eq, _, _, _⟩, ⟨hν1_pos, hν_mono, _⟩, _⟩
  let K_open : Set (Fin d → ℝ) := {x : Fin d → ℝ | gaugeNorm K x < 1}
  have hK_open_isOpen : IsOpen K_open := by
    change IsOpen {x : Fin d → ℝ | gaugeNorm K x < 1}
    rw [hK_open_eq]
    exact isOpen_interior
  let m : ℕ := k - 1
  let n : ℕ := d - k + 1
  have hmn : m + n = d := by omega
  let B_d : Module.Basis (Fin d) ℝ (Fin d → ℝ) :=
    basisOfLinearIndependentOfCardEqFinrank hb_indep (by simp)
  have hBd_apply : ∀ r : Fin d, B_d r = b r := fun r =>
    congr_fun (coe_basisOfLinearIndependentOfCardEqFinrank hb_indep (by simp)) r
  let T' : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) := B_d.equivFun.symm
  let splitL : ((Fin m → ℝ) × (Fin n → ℝ)) ≃ₗ[ℝ] (Fin d → ℝ) := splitLinearEquiv hmn
  let T : ((Fin m → ℝ) × (Fin n → ℝ)) ≃ₗ[ℝ] (Fin d → ℝ) := splitL.trans T'
  have hT_cont : Continuous T := T.toLinearMap.continuous_of_finiteDimensional
  have hT_symm_cont : Continuous T.symm := T.symm.toLinearMap.continuous_of_finiteDimensional
  have hT_single : ∀ i : Fin m, T (Pi.single i 1, 0) = b ⟨i.1, by omega⟩ := by
    intro i
    change B_d.equivFun.symm (splitL (Pi.single i 1, 0)) = b ⟨i.1, by omega⟩
    have hsp : splitL (Pi.single i 1, 0) = Pi.single (⟨i.1, by omega⟩ : Fin d) 1 := by
      ext r
      dsimp only [splitL, splitLinearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hr : (r : ℕ) < m
      · rw [dif_pos hr]
        by_cases hir : (r : ℕ) = i.1
        · have h1 : (⟨r.1, hr⟩ : Fin m) = i := Fin.ext hir
          have h2 : r = ⟨i.1, by omega⟩ := Fin.ext hir
          rw [h1, h2, Pi.single_eq_same, Pi.single_eq_same]
        · have h1 : (⟨r.1, hr⟩ : Fin m) ≠ i := fun h => hir (congrArg Fin.val h)
          have h2 : r ≠ ⟨i.1, by omega⟩ := fun h => hir (congrArg Fin.val h)
          rw [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]
      · rw [dif_neg hr]
        have h2 : r ≠ ⟨i.1, by omega⟩ := fun h => hr (by rw [h]; exact i.2)
        rw [Pi.single_eq_of_ne h2]; rfl
    rw [hsp, Module.Basis.equivFun_symm_apply, Finset.sum_eq_single ⟨i.1, by omega⟩]
    · simp [hBd_apply]
    · intro r _ hr; simp [Pi.single_eq_of_ne hr]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hV_snd_zero : ∀ y ∈ Submodule.span ℝ (Set.range fun i : Fin m => b ⟨i.1, by omega⟩),
      (T.symm y).2 = 0 := by
    let projW : (Fin d → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
      (LinearMap.snd ℝ (Fin m → ℝ) (Fin n → ℝ)).comp T.symm.toLinearMap
    intro y hy
    change y ∈ LinearMap.ker projW
    refine (Submodule.span_le.mpr ?_) hy
    rintro _ ⟨i, rfl⟩
    change (T.symm (b ⟨i.1, by omega⟩)).2 = 0
    rw [← hT_single i, T.symm_apply_apply]
  let c_T : ENNReal := ENNReal.ofReal |T'.toLinearMap.det|
  have hvol_T : ∀ S : Set ((Fin m → ℝ) × (Fin n → ℝ)),
      volume (T '' S) = c_T * (volume.prod volume) S := by
    intro S
    have himg : T '' S = T'.toLinearMap '' (splitL '' S) := Set.image_comp T' splitL S
    rw [himg, Measure.addHaar_image_linearMap volume T'.toLinearMap (splitL '' S)]
    congr 1
    have hemb : MeasurableEmbedding splitL :=
      Homeomorph.measurableEmbedding
        { toEquiv := splitL.toEquiv
          continuous_toFun := splitL.toLinearMap.continuous_of_finiteDimensional
          continuous_invFun := splitL.symm.toLinearMap.continuous_of_finiteDimensional }
    calc volume (splitL '' S)
        = (volume.prod volume) (splitL ⁻¹' (splitL '' S)) :=
            ((volume_preserving_splitLinearEquiv hmn).measure_preimage_emb hemb (splitL '' S)).symm
      _ = (volume.prod volume) S := by rw [Set.preimage_image_eq S splitL.injective]
  let ιV : (Fin m → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    T.toLinearMap.comp (LinearMap.inl ℝ (Fin m → ℝ) (Fin n → ℝ))
  let Λ_V : Submodule ℤ (Fin m → ℝ) := Λ.comap (ιV.restrictScalars ℤ)
  have hmem_ΛV : ∀ v : Fin m → ℝ, v ∈ Λ_V ↔ T (v, 0) ∈ Λ := fun _ => Iff.rfl
  let f_lat : Λ_V → Λ := fun v => ⟨T (v.1, 0), v.2⟩
  have hf_cont : Continuous f_lat :=
    (hT_cont.comp (continuous_subtype_val.prodMk continuous_const)).subtype_mk _
  have hf_inj : Function.Injective f_lat := by
    intro x y hxy
    have hTxy : T (x.1, 0) = T (y.1, 0) := congrArg Subtype.val hxy
    exact Subtype.ext (congrArg Prod.fst (T.injective hTxy))
  have : DiscreteTopology Λ_V :=
    ⟨le_bot_iff.mp fun s _ => by
      rw [← Set.preimage_image_eq s hf_inj]
      exact (isOpen_discrete _).preimage hf_cont⟩
  have : Countable Λ_V.toAddSubgroup := countable_subgroup_of_discrete Λ_V
  have : IsZLattice ℝ Λ_V := by
    refine ⟨eq_top_iff.mpr fun v _ => ?_⟩
    have hv : v = ∑ i : Fin m, v i • Pi.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (v i) (Submodule.subset_span ?_)
    change T (Pi.single i 1, 0) ∈ Λ
    rw [hT_single i]
    exact hb_mem ⟨i.1, by omega⟩
  obtain ⟨F_V, hFV_meas, hFV_fd, hFV_cov, hFV_inj⟩ := exists_exact_fundamentalDomain Λ_V
  let A_of : ℝ → Set (Fin d → ℝ) := fun u => (fun x : Fin d → ℝ => u • x) '' K_open
  let S_of : ℝ → (Fin n → ℝ) → Set (Fin m → ℝ) := fun u w => {v : Fin m → ℝ | T (v, w) ∈ A_of u}
  let P_of : ℝ → Set ((Fin m → ℝ) × (Fin n → ℝ)) := fun u =>
    (F_V ×ˢ Set.univ) ∩
      ⋃ g : Λ_V.toAddSubgroup,
        (fun p : (Fin m → ℝ) × (Fin n → ℝ) => (p.1 - (g : Fin m → ℝ), p.2)) ⁻¹' (T ⁻¹' A_of u)
  let μ_V : Set (Fin m → ℝ) → ENNReal := fun S =>
    volume (F_V ∩ Set.image2 (fun x y => x + y) S (Λ_V : Set (Fin m → ℝ)))
  have hP_meas : ∀ u : ℝ, 0 < u → MeasurableSet (P_of u) := by
    intro u hu
    refine (hFV_meas.prod MeasurableSet.univ).inter (MeasurableSet.iUnion fun g => ?_)
    have hopen : IsOpen (T ⁻¹' A_of u) := (isOpen_smul_open hK_open_isOpen hu).preimage hT_cont
    have hshift : Continuous (fun p : (Fin m → ℝ) × (Fin n → ℝ) => (p.1 - (g : Fin m → ℝ), p.2)) :=
      (continuous_fst.sub continuous_const).prodMk continuous_snd
    exact (hopen.preimage hshift).measurableSet
  have hP_slice : ∀ (u : ℝ) (w : Fin n → ℝ),
      (fun v : Fin m → ℝ => (v, w)) ⁻¹' (P_of u) =
        F_V ∩ Set.image2 (fun x y => x + y) (S_of u w) (Λ_V : Set (Fin m → ℝ)) := by
    intro u w
    ext v
    simp only [P_of, S_of, Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ,
      and_true, Set.mem_iUnion, Set.mem_image2, Set.mem_ofPred_eq, SetLike.mem_coe]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨⟨ℓ, hℓ⟩, hmem⟩
      exact ⟨v - ℓ, hmem, ℓ, hℓ, sub_add_cancel v ℓ⟩
    · rintro ⟨a, ha, ℓ, hℓ, rfl⟩
      refine ⟨⟨ℓ, hℓ⟩, ?_⟩
      simpa using ha
  have hslice_meas : ∀ u : ℝ, 0 < u → Measurable (fun w : Fin n → ℝ => μ_V (S_of u w)) := by
    intro u hu
    have hm := measurable_measure_prodMk_right (μ := (volume : Measure (Fin m → ℝ))) (hP_meas u hu)
    simpa only [μ_V, hP_slice] using hm
  have hμ_eq_lintegral : ∀ u : ℝ,
      succMinima Λ K (k - 1) / 2 ≤ u → u < succMinima Λ K k / 2 →
      volume (F ∩ Set.image2 (fun x y => x + y) (A_of u) (Λ : Set (Fin d → ℝ))) =
        c_T * ∫⁻ w : Fin n → ℝ, μ_V (S_of u w) ∂volume := by
    intro u hu_ge hu_lt
    have hν_prev_pos : 0 < succMinima Λ K (k - 1) :=
      lt_of_lt_of_le hν1_pos (hν_mono 1 (k - 1) le_rfl (by omega) (by omega))
    have hu_pos : 0 < u := lt_of_lt_of_le (half_pos hν_prev_pos) hu_ge
    let B_u : Set (Fin d → ℝ) := T '' (P_of u)
    have hBu_meas : NullMeasurableSet B_u volume := by
      have hpre : B_u = T.symm ⁻¹' (P_of u) := by
        ext x
        simp only [B_u, Set.mem_image, Set.mem_preimage]
        constructor
        · rintro ⟨p, hp, rfl⟩; rwa [T.symm_apply_apply]
        · intro hx; exact ⟨T.symm x, hx, T.apply_symm_apply x⟩
      rw [hpre]
      exact ((hP_meas u hu_pos).preimage hT_symm_cont.measurable).nullMeasurableSet
    have hBu_cov : Set.image2 (fun x y => x + y) B_u (Λ : Set (Fin d → ℝ)) =
        Set.image2 (fun x y => x + y) (A_of u) (Λ : Set (Fin d → ℝ)) := by
      ext z
      simp only [B_u, Set.mem_image2, Set.mem_image, SetLike.mem_coe]
      constructor
      · rintro ⟨_, ⟨⟨v, w⟩, hvw, rfl⟩, ℓ, hℓ, rfl⟩
        have hv_mem : v ∈ F_V ∩ Set.image2 (fun x y => x + y) (S_of u w) (Λ_V : Set (Fin m → ℝ)) := by
          rw [← hP_slice]; exact hvw
        rcases hv_mem.2 with ⟨a_v, ha_v, ℓ_v, hℓ_v, rfl⟩
        refine ⟨T (a_v, w), ha_v, T (ℓ_v, 0) + ℓ, Λ.add_mem ((hmem_ΛV ℓ_v).mp hℓ_v) hℓ, ?_⟩
        have hsplit : T (a_v + ℓ_v, w) = T (a_v, w) + T (ℓ_v, 0) := by
          rw [← map_add]; congr 1; ext <;> simp
        rw [hsplit, add_assoc]
      · rintro ⟨a, ha, ℓ, hℓ, rfl⟩
        let p := T.symm a
        have hp_eq : T (p.1, p.2) = a := T.apply_symm_apply a
        obtain ⟨ℓ_v, hℓ_v, hv_FV⟩ := hFV_cov p.1
        have hp_mem : (p.1 + ℓ_v, p.2) ∈ P_of u := by
          change p.1 + ℓ_v ∈ (fun v => (v, p.2)) ⁻¹' (P_of u)
          rw [hP_slice]
          exact ⟨hv_FV, ⟨p.1, by simpa [S_of, hp_eq] using ha, ℓ_v, hℓ_v, rfl⟩⟩
        refine ⟨T (p.1 + ℓ_v, p.2), ⟨(p.1 + ℓ_v, p.2), hp_mem, rfl⟩,
          ℓ - T (ℓ_v, 0), Λ.sub_mem hℓ ((hmem_ΛV ℓ_v).mp hℓ_v), ?_⟩
        have hsplit : T (p.1 + ℓ_v, p.2) = a + T (ℓ_v, 0) := by
          rw [← hp_eq, ← map_add]; congr 1; ext <;> simp
        rw [hsplit]
        abel
    have hBu_inj : ∀ x₁ ∈ B_u, ∀ x₂ ∈ B_u, x₁ - x₂ ∈ Λ → x₁ = x₂ := by
      rintro _ ⟨⟨v₁, w₁⟩, h₁, rfl⟩ _ ⟨⟨v₂, w₂⟩, h₂, rfl⟩ hsub
      have hv₁ : v₁ ∈ F_V ∩ Set.image2 (fun x y => x + y) (S_of u w₁) (Λ_V : Set (Fin m → ℝ)) := by
        rw [← hP_slice]; exact h₁
      have hv₂ : v₂ ∈ F_V ∩ Set.image2 (fun x y => x + y) (S_of u w₂) (Λ_V : Set (Fin m → ℝ)) := by
        rw [← hP_slice]; exact h₂
      rcases hv₁.2 with ⟨a₁, ha₁, ℓ₁, hℓ₁, rfl⟩
      rcases hv₂.2 with ⟨a₂, ha₂, ℓ₂, hℓ₂, rfl⟩
      let y₁ := T (a₁, w₁)
      let y₂ := T (a₂, w₂)
      have hx₁ : T (a₁ + ℓ₁, w₁) = y₁ + T (ℓ₁, 0) := by
        rw [← map_add]; congr 1; ext <;> simp
      have hx₂ : T (a₂ + ℓ₂, w₂) = y₂ + T (ℓ₂, 0) := by
        rw [← map_add]; congr 1; ext <;> simp
      have hy_sub_Λ : y₁ - y₂ ∈ Λ := by
        have heq : y₁ - y₂ = (T (a₁ + ℓ₁, w₁) - T (a₂ + ℓ₂, w₂)) - T (ℓ₁, 0) + T (ℓ₂, 0) := by
          rw [hx₁, hx₂]; abel
        rw [heq]
        exact Λ.add_mem (Λ.sub_mem hsub ((hmem_ΛV ℓ₁).mp hℓ₁)) ((hmem_ΛV ℓ₂).mp hℓ₂)
      have hy₁_norm : gaugeNorm K y₁ < u := (mem_smul_open_iff hg_hom hu_pos).mp ha₁
      have hy₂_norm : gaugeNorm K y₂ < u := (mem_smul_open_iff hg_hom hu_pos).mp ha₂
      have hneg₂ : gaugeNorm K (-y₂) = gaugeNorm K y₂ := by
        have := hg_hom (-1) y₂; simpa using this
      have hy_norm_le : gaugeNorm K (y₁ - y₂) ≤ 2 * u := by
        have hlt : gaugeNorm K (y₁ - y₂) < 2 * u := by
          calc gaugeNorm K (y₁ - y₂)
              = gaugeNorm K (y₁ + -y₂) := by rw [sub_eq_add_neg]
            _ ≤ gaugeNorm K y₁ + gaugeNorm K (-y₂) := hg_tri y₁ (-y₂)
            _ = gaugeNorm K y₁ + gaugeNorm K y₂ := by rw [hneg₂]
            _ < u + u := add_lt_add hy₁_norm hy₂_norm
            _ = 2 * u := by ring
        exact hlt.le
      have hy_in_V : y₁ - y₂ ∈ Submodule.span ℝ (Set.range fun i : Fin m => b ⟨i.1, by omega⟩) :=
        mem_span_prefix_of_gaugeNorm_le hd Λ K hK b hb_mem hb_indep hb_norm hk2 hkd
          (by linarith) (by linarith) hy_sub_Λ hy_norm_le
      have hw_eq : w₁ = w₂ := by
        have h0 := hV_snd_zero (y₁ - y₂) hy_in_V
        have hsymm : T.symm (y₁ - y₂) = (a₁ - a₂, w₁ - w₂) := by
          rw [map_sub, T.symm_apply_apply, T.symm_apply_apply]; rfl
        rw [hsymm] at h0
        exact sub_eq_zero.mp h0
      subst hw_eq
      have hv_sub_ΛV : (a₁ + ℓ₁) - (a₂ + ℓ₂) ∈ Λ_V := by
        rw [hmem_ΛV]
        have heq : T ((a₁ + ℓ₁) - (a₂ + ℓ₂), 0) = T (a₁ + ℓ₁, w₁) - T (a₂ + ℓ₂, w₁) := by
          rw [← map_sub]; congr 1; ext <;> simp
        rw [heq]
        exact hsub
      have hv_eq : a₁ + ℓ₁ = a₂ + ℓ₂ := hFV_inj (a₁ + ℓ₁) hv₁.1 (a₂ + ℓ₂) hv₂.1 hv_sub_ΛV
      dsimp only
      rw [hv_eq]
    rw [← hBu_cov, covering_volume_eq Λ hF hBu_meas hBu_inj, hvol_T,
        Measure.prod_apply_symm (hP_meas u hu_pos)]
    congr 1
    refine lintegral_congr fun w => ?_
    rw [hP_slice]
  let ν_prev : ℝ := succMinima Λ K (k - 1)
  let ν_k : ℝ := succMinima Λ K k
  let s : ℝ := ν_prev / 2
  have hν_prev_pos : 0 < ν_prev :=
    lt_of_lt_of_le hν1_pos (hν_mono 1 (k - 1) le_rfl (by omega) (by omega))
  have hs_pos : 0 < s := half_pos hν_prev_pos
  have hs_lt : s < ν_k / 2 := by dsimp only [s, ν_prev, ν_k]; linarith
  let M_s_enn : ENNReal := volume (F ∩ Set.image2 (fun x y => x + y) (A_of s) (Λ : Set (Fin d → ℝ)))
  let M_k_enn : ENNReal := volume (F ∩ Set.image2 (fun x y => x + y) (A_of (ν_k / 2)) (Λ : Set (Fin d → ℝ)))
  have hMk_ne_top : M_k_enn ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono Set.inter_subset_left) (volume_fundamentalDomain_lt_top Λ F hF)).ne
  have hscale_t : ∀ t : ℝ, s < t → t < ν_k / 2 → (t / s) ^ n * M_s_enn.toReal ≤ M_k_enn.toReal := by
    intro t ht_gt ht_lt
    have ht_pos : 0 < t := lt_trans hs_pos ht_gt
    let r : ℝ := t / s
    have hr_gt1 : 1 < r := (one_lt_div hs_pos).mpr ht_gt
    have hr_pos : 0 < r := lt_trans zero_lt_one hr_gt1
    have hrs : r * s = t := div_mul_cancel₀ t hs_pos.ne'
    have hslice_le : ∀ w : Fin n → ℝ, μ_V (S_of s w) ≤ μ_V (S_of t (r • w)) := by
      intro w
      by_cases hne : (S_of s w).Nonempty
      · obtain ⟨v₀, hv₀⟩ := hne
        let c : Fin m → ℝ := (r - 1) • v₀
        have hv₀_norm : gaugeNorm K (T (v₀, w)) < s := (mem_smul_open_iff hg_hom hs_pos).mp hv₀
        have hsub_S : c +ᵥ S_of s w ⊆ S_of t (r • w) := by
          rintro _ ⟨v, hv, rfl⟩
          have hv_norm : gaugeNorm K (T (v, w)) < s := (mem_smul_open_iff hg_hom hs_pos).mp hv
          change T (c + v, r • w) ∈ A_of t
          rw [mem_smul_open_iff hg_hom ht_pos]
          have hlin : T (c + v, r • w) = (r - 1) • T (v₀, w) + T (v, w) := by
            rw [← map_smul, ← map_add]
            congr 1
            ext i
            · rfl
            · simp only [Prod.smul_snd, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              ring
          calc gaugeNorm K (T (c + v, r • w))
              = gaugeNorm K ((r - 1) • T (v₀, w) + T (v, w)) := by rw [hlin]
            _ ≤ gaugeNorm K ((r - 1) • T (v₀, w)) + gaugeNorm K (T (v, w)) := hg_tri _ _
            _ = (r - 1) * gaugeNorm K (T (v₀, w)) + gaugeNorm K (T (v, w)) := by
                  rw [hg_hom, abs_of_pos (sub_pos.mpr hr_gt1)]
            _ < (r - 1) * s + s := by nlinarith
            _ = r * s := by ring
            _ = t := hrs
        have hSus_meas : NullMeasurableSet (S_of s w) volume := by
          have hopen : IsOpen (S_of s w) :=
            (isOpen_smul_open hK_open_isOpen hs_pos).preimage
              (hT_cont.comp (continuous_id.prodMk continuous_const))
          exact hopen.measurableSet.nullMeasurableSet
        calc μ_V (S_of s w)
            = μ_V (c +ᵥ S_of s w) := (torus_measure_vadd Λ_V hFV_fd hSus_meas c).symm
          _ ≤ μ_V (S_of t (r • w)) :=
                measure_mono (Set.inter_subset_inter Set.Subset.rfl
                  (Set.image2_subset hsub_S Set.Subset.rfl))
      · have hempty : S_of s w = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
        simp [μ_V, hempty]
    have hlint_le : ENNReal.ofReal (r ^ n) * ∫⁻ w : Fin n → ℝ, μ_V (S_of s w) ∂volume ≤
        ∫⁻ w : Fin n → ℝ, μ_V (S_of t w) ∂volume := by
      calc ENNReal.ofReal (r ^ n) * ∫⁻ w : Fin n → ℝ, μ_V (S_of s w) ∂volume
          ≤ ENNReal.ofReal (r ^ n) * ∫⁻ w : Fin n → ℝ, μ_V (S_of t (r • w)) ∂volume := by
              gcongr with w; exact hslice_le w
        _ = ∫⁻ w : Fin n → ℝ, μ_V (S_of t w) ∂volume :=
              lintegral_comp_const_smul hr_pos (hslice_meas t ht_pos)
    have hAt_sub : A_of t ⊆ A_of (ν_k / 2) := by
      intro x hx
      rw [mem_smul_open_iff hg_hom (lt_trans ht_pos ht_lt)]
      exact lt_trans ((mem_smul_open_iff hg_hom ht_pos).mp hx) ht_lt
    have hMt_le : volume (F ∩ Set.image2 (fun x y => x + y) (A_of t) (Λ : Set (Fin d → ℝ))) ≤ M_k_enn :=
      measure_mono (Set.inter_subset_inter Set.Subset.rfl
        (Set.image2_subset hAt_sub Set.Subset.rfl))
    have henn_le : ENNReal.ofReal (r ^ n) * M_s_enn ≤ M_k_enn := by
      calc ENNReal.ofReal (r ^ n) * M_s_enn
          = ENNReal.ofReal (r ^ n) * (c_T * ∫⁻ w : Fin n → ℝ, μ_V (S_of s w) ∂volume) := by
              dsimp only [M_s_enn]; rw [hμ_eq_lintegral s le_rfl hs_lt]
        _ = c_T * (ENNReal.ofReal (r ^ n) * ∫⁻ w : Fin n → ℝ, μ_V (S_of s w) ∂volume) := by
              rw [mul_left_comm]
        _ ≤ c_T * ∫⁻ w : Fin n → ℝ, μ_V (S_of t w) ∂volume := by gcongr
        _ = volume (F ∩ Set.image2 (fun x y => x + y) (A_of t) (Λ : Set (Fin d → ℝ))) :=
              (hμ_eq_lintegral t ht_gt.le ht_lt).symm
        _ ≤ M_k_enn := hMt_le
    have hreal := ENNReal.toReal_mono hMk_ne_top henn_le
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr_pos.le n)] at hreal
  have hcont : Continuous (fun t : ℝ => (t / s) ^ n * M_s_enn.toReal) :=
    ((continuous_id.div_const s).pow n).mul continuous_const
  have hlim : Filter.Tendsto (fun t : ℝ => (t / s) ^ n * M_s_enn.toReal)
      (nhdsWithin (ν_k / 2) (Set.Ioo s (ν_k / 2)))
      (nhds (((ν_k / 2) / s) ^ n * M_s_enn.toReal)) :=
    hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have : (nhdsWithin (ν_k / 2) (Set.Ioo s (ν_k / 2))).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hs_lt.ne]
    exact ⟨hs_lt.le, le_rfl⟩
  have hevent : ∀ᶠ t in nhdsWithin (ν_k / 2) (Set.Ioo s (ν_k / 2)),
      (t / s) ^ n * M_s_enn.toReal ≤ M_k_enn.toReal :=
    eventually_nhdsWithin_of_forall fun t ht => hscale_t t ht.1 ht.2
  have hle_lim := le_of_tendsto hlim hevent
  have hratio : (ν_k / 2) / s = ν_k / ν_prev :=
    div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0) ν_k ν_prev
  rwa [hratio] at hle_lim

theorem torus_measure_scaling_step {d : ℕ} (hd : 1 ≤ d)
    (Λ : Submodule ℤ (Fin d → ℝ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (F : Set (Fin d → ℝ))
    (hF : MeasureTheory.IsAddFundamentalDomain Λ.toAddSubgroup F MeasureTheory.volume)
    (K : Set (Fin d → ℝ)) (hK : IsSymmConvexBody K)
    (b : Fin d → (Fin d → ℝ)) (hb_mem : ∀ i : Fin d, b i ∈ Λ)
    (hb_indep : LinearIndependent ℝ b)
    (hb_norm : ∀ i : Fin d, gaugeNorm K (b i) = succMinima Λ K ((i : ℕ) + 1)) :
    (MeasureTheory.volume
        (F ∩ Set.image2 (fun x y : Fin d → ℝ => x + y)
          ((fun x : Fin d → ℝ => (succMinima Λ K 1 / 2) • x) ''
            {x : Fin d → ℝ | gaugeNorm K x < 1})
          (Λ : Set (Fin d → ℝ)))).toReal =
      (succMinima Λ K 1 / 2) ^ d *
        (MeasureTheory.volume {x : Fin d → ℝ | gaugeNorm K x < 1}).toReal ∧
    ∀ k : ℕ, 2 ≤ k → k ≤ d →
      (succMinima Λ K k / succMinima Λ K (k - 1)) ^ (d - k + 1) *
        (MeasureTheory.volume
          (F ∩ Set.image2 (fun x y : Fin d → ℝ => x + y)
            ((fun x : Fin d → ℝ => (succMinima Λ K (k - 1) / 2) • x) ''
              {x : Fin d → ℝ | gaugeNorm K x < 1})
            (Λ : Set (Fin d → ℝ)))).toReal ≤
      (MeasureTheory.volume
        (F ∩ Set.image2 (fun x y : Fin d → ℝ => x + y)
          ((fun x : Fin d → ℝ => (succMinima Λ K k / 2) • x) ''
            {x : Fin d → ℝ | gaugeNorm K x < 1})
          (Λ : Set (Fin d → ℝ)))).toReal := by
  refine ⟨torus_measure_part1 hd Λ F hF K hK, ?_⟩
  intro k hk2 hkd
  rcases exists_basis_attaining_succMinima Λ K hd hK with ⟨_, ⟨hν1_pos, hν_mono, _⟩, _⟩
  have hν_prev_pos : 0 < succMinima Λ K (k - 1) :=
    lt_of_lt_of_le hν1_pos (hν_mono 1 (k - 1) le_rfl (by omega) (by omega))
  have hν_le : succMinima Λ K (k - 1) ≤ succMinima Λ K k :=
    hν_mono (k - 1) k (by omega) (by omega) hkd
  rcases eq_or_lt_of_le hν_le with hEq | hlt
  · rw [hEq, div_self (hEq ▸ hν_prev_pos).ne', one_pow, one_mul]
  · exact torus_measure_part2_strict hd Λ F hF K hK b hb_mem hb_indep hb_norm
      k hk2 hkd hlt

end Cl3SecondMoment
end
