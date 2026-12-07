-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/ArrangementGeneralPosition.lean, DifferentialGeometry/Topology/PiecewiseLinear/ArrangementGeneralPositionDimension.lean, DifferentialGeometry/Topology/PiecewiseLinear/RuledSurfaceOfPlanePencils.lean, DifferentialGeometry/Topology/PiecewiseLinear/GenericPlacementSteps.lean, DifferentialGeometry/Topology/PiecewiseLinear/GenericPlacementClauses.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.Triangulation
import Submission.DG.Topology.PiecewiseLinear.GeneralPosition
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Operations

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ArrangementGeneralPosition.lean ======
section


open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def arrangementDirection {κ : Type*} (l : κ → E →ᵃ[ℝ] ℝ) (x : E) : Submodule ℝ E :=
  ⨅ k : {k : κ // l k x = 0}, LinearMap.ker (l k).linear

def arrangementLayer {κ : Type*} (l : κ → E →ᵃ[ℝ] ℝ) (x : E) : AffineSubspace ℝ E :=
  AffineSubspace.mk' x (arrangementDirection l x)

theorem mem_arrangementDirection_iff {κ : Type*} (l : κ → E →ᵃ[ℝ] ℝ) {x v : E} :
    v ∈ arrangementDirection l x ↔ ∀ k, l k x = 0 → (l k).linear v = 0 := by
  simp only [arrangementDirection, Submodule.mem_iInf, LinearMap.mem_ker, Subtype.forall]

theorem mem_arrangementLayer_iff {κ : Type*} (l : κ → E →ᵃ[ℝ] ℝ) {x y : E} :
    y ∈ arrangementLayer l x ↔ ∀ k, l k x = 0 → l k y = 0 := by
  rw [arrangementLayer, AffineSubspace.mem_mk', mem_arrangementDirection_iff]
  constructor
  · intro h k hk
    have hmap := (l k).linearMap_vsub y x
    calc
      l k y = l k y - l k x := by rw [hk, sub_zero]
      _ = (l k).linear (y - x) := by simpa only [vsub_eq_sub] using hmap.symm
      _ = 0 := by simpa only [vsub_eq_sub] using h k hk
  · intro h k hk
    have hmap := (l k).linearMap_vsub y x
    simpa only [vsub_eq_sub, h k hk, hk, sub_self] using hmap

theorem self_mem_arrangementLayer {κ : Type*} (l : κ → E →ᵃ[ℝ] ℝ) (x : E) :
    x ∈ arrangementLayer l x := by
  rw [mem_arrangementLayer_iff]
  exact fun _ h => h

theorem direction_arrangementLayer {κ : Type*} (l : κ → E →ᵃ[ℝ] ℝ) (x : E) :
    (arrangementLayer l x).direction = arrangementDirection l x :=
  AffineSubspace.direction_mk' _ _

theorem openCell_subset_arrangementLayer {κ : Type*} (l : κ → E →ᵃ[ℝ] ℝ) (x : E) :
    openCell l (signVec l x) ⊆ arrangementLayer l x := by
  intro y hy
  change y ∈ arrangementLayer l x
  rw [mem_arrangementLayer_iff]
  intro k hk
  have hsign := congrFun hy k
  exact sign_eq_zero_iff.mp (hsign.trans (sign_eq_zero_iff.mpr hk))

theorem arrangementLayer_eq_of_mem_openCell {κ : Type*} (l : κ → E →ᵃ[ℝ] ℝ) {x y : E}
    (hy : y ∈ openCell l (signVec l x)) : arrangementLayer l y = arrangementLayer l x := by
  ext z
  simp only [mem_arrangementLayer_iff]
  have hsign : signVec l y = signVec l x := hy
  constructor
  · intro h k hk
    apply h k
    have hsignk := congrFun hsign k
    exact sign_eq_zero_iff.mp (hsignk.trans (sign_eq_zero_iff.mpr hk))
  · intro h k hk
    apply h k
    have hsignk := congrFun hsign k
    exact sign_eq_zero_iff.mp (hsignk.symm.trans (sign_eq_zero_iff.mpr hk))

theorem openCell_mem_nhdsWithin_arrangementLayer {κ : Type*} [Finite κ]
    [FiniteDimensional ℝ E] (l : κ → E →ᵃ[ℝ] ℝ) (x : E) :
    openCell l (signVec l x) ∈ 𝓝[arrangementLayer l x] x := by
  let U : Set E := ⋂ k,
    ({y | 0 < l k x → 0 < l k y} ∩ {y | l k x < 0 → l k y < 0})
  have hUopen : IsOpen U := by
    apply isOpen_iInter_of_finite
    intro k
    exact (isOpen_setOf_imp _
      (isOpen_lt continuous_const (l k).continuous_of_finiteDimensional)).inter
      (isOpen_setOf_imp _ (isOpen_lt (l k).continuous_of_finiteDimensional continuous_const))
  have hxU : x ∈ U := by
    rw [mem_iInter]
    exact fun _ => ⟨id, id⟩
  apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
  refine ⟨U, hUopen.mem_nhds hxU, ?_⟩
  rintro y ⟨hyU, hyL⟩
  funext k
  have hyUk := mem_iInter.mp hyU k
  change SignType.sign (l k y) = SignType.sign (l k x)
  rcases lt_trichotomy (l k x) 0 with hxneg | hxzero | hxpos
  · exact (sign_eq_neg_one_iff.mpr (hyUk.2 hxneg)).trans (sign_eq_neg_one_iff.mpr hxneg).symm
  · have hyzero := (mem_arrangementLayer_iff l).mp hyL k hxzero
    rw [hyzero, hxzero]
  · exact (sign_eq_one_iff.mpr (hyUk.1 hxpos)).trans (sign_eq_one_iff.mpr hxpos).symm

open Classical in
theorem exists_mem_openCell_notMem_affineSubspaces {κ ι : Type*} [Finite κ] [Finite ι]
    [FiniteDimensional ℝ E] (l : κ → E →ᵃ[ℝ] ℝ) (A : ι → AffineSubspace ℝ E)
    (x : E) (hA : ∀ i, ¬arrangementLayer l x ≤ A i) {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ openCell l (signVec l x), dist y x < ε ∧ ∀ i, y ∉ A i := by
  let H := arrangementDirection l x
  let e : H →ᵃ[ℝ] E := H.subtype.toAffineMap + AffineMap.const ℝ H x
  let B : ι → AffineSubspace ℝ H := fun i => (A i).comap e
  have hB : ∀ i, B i ≠ ⊤ := by
    intro i hi
    apply hA i
    intro y hy
    let z : H := ⟨y - x, by
      change y - x ∈ arrangementDirection l x
      rw [← vsub_eq_sub, ← direction_arrangementLayer l x]
      exact AffineSubspace.vsub_mem_direction hy (self_mem_arrangementLayer l x)⟩
    have hz : z ∈ B i := by rw [hi]; exact Set.mem_univ z
    rw [AffineSubspace.mem_comap] at hz
    have heq : e z = y := by
      change (z : E) + x = y
      simp only [z]
      abel
    rwa [heq] at hz
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.mem_nhdsWithin_iff.mp (openCell_mem_nhdsWithin_arrangementLayer l x)
  obtain ⟨z, hzclose, hzavoid⟩ :=
    exists_mem_ball_notMem_affineSubspaces B hB (x := (0 : H)) (lt_min hε hδ)
  let y := e z
  have hyL : y ∈ arrangementLayer l x := by
    change (z : E) + x ∈ arrangementLayer l x
    rw [arrangementLayer, AffineSubspace.mem_mk']
    simpa only [vsub_eq_sub, add_sub_cancel_right, H] using z.property
  have hydist : dist y x = dist z 0 := by
    change dist ((z : E) + x) x = dist z 0
    simp only [dist_eq_norm, add_sub_cancel_right, sub_zero]
    rfl
  have hyball : y ∈ ball x δ := by
    rw [mem_ball, hydist]
    exact hzclose.trans_le (min_le_right ε δ)
  refine ⟨y, hball ⟨hyball, hyL⟩, ?_, ?_⟩
  · rw [hydist]
    exact hzclose.trans_le (min_le_left ε δ)
  · intro i hyA
    apply hzavoid i
    rw [AffineSubspace.mem_comap]
    exact hyA

open Classical in
theorem exists_small_vertexMap_avoiding_in_arrangement {κ ι η : Type*} [Finite κ] [Finite η]
    [FiniteDimensional ℝ E] (l : κ → E →ᵃ[ℝ] ℝ) (V B : Finset ι)
    (φ₀ : ι → E) (A : ι → η → AffineSubspace ℝ E)
    (hA : ∀ v ∈ V \ B, ∀ j, ¬arrangementLayer l (φ₀ v) ≤ A v j)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ι → E, EqOn φ φ₀ ((V \ B : Finset ι) : Set ι)ᶜ ∧
      (∀ v, dist (φ v) (φ₀ v) < ε) ∧
        (∀ v, φ v ∈ openCell l (signVec l (φ₀ v))) ∧
          ∀ v ∈ V \ B, ∀ j, φ v ∉ A v j := by
  have hsel : ∀ v : ι, ∃ y : E,
      (v ∉ V \ B → y = φ₀ v) ∧ y ∈ openCell l (signVec l (φ₀ v)) ∧
        dist y (φ₀ v) < ε ∧ (v ∈ V \ B → ∀ j, y ∉ A v j) := by
    intro v
    by_cases hv : v ∈ V \ B
    · obtain ⟨y, hycell, hyclose, hyavoid⟩ :=
        exists_mem_openCell_notMem_affineSubspaces l (A v) (φ₀ v) (hA v hv) hε
      exact ⟨y, fun h => False.elim (h hv), hycell, hyclose, fun _ => hyavoid⟩
    · exact ⟨φ₀ v, fun _ => rfl, mem_openCell_signVec l (φ₀ v), by simpa using hε,
        fun h => False.elim (hv h)⟩
  choose φ hfix hcell hclose havoid using hsel
  exact ⟨φ, fun v hv => hfix v hv, hclose, hcell, fun v hv => havoid v hv⟩

open Classical in
theorem exists_small_update_affineIndependent_in_arrangement {κ ι η : Type*} [Finite κ] [Finite η]
    [FiniteDimensional ℝ E] (l : κ → E →ᵃ[ℝ] ℝ) (φ : ι → E) (v : ι)
    (s : η → Finset ι) (hv : ∀ j, v ∉ s j)
    (hs : ∀ j, AffineIndependent ℝ (fun w : s j => φ (w : ι)))
    (hroom : ∀ j, ¬arrangementLayer l (φ v) ≤ affineSpan ℝ (s j |>.image φ : Set E))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : ι → E, EqOn ψ φ ({v} : Set ι)ᶜ ∧ (∀ w, dist (ψ w) (φ w) < ε) ∧
      ψ v ∈ openCell l (signVec l (φ v)) ∧
        ∀ j, AffineIndependent ℝ (fun w : (insert v (s j) : Finset ι) => ψ (w : ι)) := by
  let A : η → AffineSubspace ℝ E := fun j => affineSpan ℝ (s j |>.image φ : Set E)
  obtain ⟨p, hpcell, hpclose, hpavoid⟩ :=
    exists_mem_openCell_notMem_affineSubspaces l A (φ v) hroom hε
  let ψ := Function.update φ v p
  refine ⟨ψ, ?_, ?_, ?_, ?_⟩
  · intro w hw
    exact Function.update_of_ne
      (by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hw) p φ
  · intro w
    by_cases hw : w = v
    · subst w
      simpa only [ψ, Function.update_self] using hpclose
    · simpa only [ψ, Function.update_of_ne hw, dist_self] using hε
  · simpa only [ψ, Function.update_self] using hpcell
  · intro j
    exact affineIndependent_update_insert (hv j) (hs j) (hpavoid j)

open Classical in
theorem arrangementLayer_not_le_affineSpan_of_affineIndependent {κ ι : Type*}
    [FiniteDimensional ℝ E] (l : κ → E →ᵃ[ℝ] ℝ) (φ : ι → E) (v : ι)
    (s : Finset ι) (hs : AffineIndependent ℝ (fun w : s => φ (w : ι)))
    (hcard : s.card ≤ Module.finrank ℝ (arrangementDirection l (φ v))) :
    ¬arrangementLayer l (φ v) ≤ affineSpan ℝ (s.image φ : Set E) := by
  intro hle
  by_cases hsempty : s = ∅
  · have hv := hle (self_mem_arrangementLayer l (φ v))
    rw [hsempty, Finset.image_empty, Finset.coe_empty, AffineSubspace.span_empty] at hv
    change φ v ∈ ((⊥ : AffineSubspace ℝ E) : Set E) at hv
    rw [AffineSubspace.bot_coe] at hv
    exact hv
  · have hsne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hsempty
    let _ : Nonempty s := ⟨⟨hsne.choose, hsne.choose_spec⟩⟩
    have hrange : Set.range (fun w : s => φ (w : ι)) = (s.image φ : Set E) := by
      ext y
      simp
    have hrank := hs.finrank_vectorSpan_add_one
    change Module.finrank ℝ (vectorSpan ℝ (Set.range (fun w : s => φ (w : ι)))) + 1 =
      Fintype.card s at hrank
    rw [hrange] at hrank
    have hdim := Submodule.finrank_mono (AffineSubspace.direction_le hle)
    rw [direction_arrangementLayer, direction_affineSpan] at hdim
    simp only [Fintype.card_coe] at hrank
    omega

def arrangementEnvelope {κ ι : Type*} (l : κ → E →ᵃ[ℝ] ℝ) (φ₀ : ι → E)
    (s : Finset ι) : AffineSubspace ℝ E :=
  affineSpan ℝ {x | ∃ v ∈ s, x ∈ arrangementLayer l (φ₀ v)}

theorem arrangementLayer_le_arrangementEnvelope {κ ι : Type*} (l : κ → E →ᵃ[ℝ] ℝ)
    (φ₀ : ι → E) {s : Finset ι} {v : ι} (hv : v ∈ s) :
    arrangementLayer l (φ₀ v) ≤ arrangementEnvelope l φ₀ s := by
  intro x hx
  exact subset_affineSpan ℝ _ ⟨v, hv, hx⟩

theorem mem_arrangementEnvelope_of_mem_openCell {κ ι : Type*} (l : κ → E →ᵃ[ℝ] ℝ)
    (φ₀ φ : ι → E) {s : Finset ι} {v : ι} (hv : v ∈ s)
    (hφ : φ v ∈ openCell l (signVec l (φ₀ v))) : φ v ∈ arrangementEnvelope l φ₀ s :=
  arrangementLayer_le_arrangementEnvelope l φ₀ hv (openCell_subset_arrangementLayer l (φ₀ v) hφ)

open Classical in
theorem vectorSpan_sup_eq_direction_of_affineIndependent_subsets {ι : Type*}
    [FiniteDimensional ℝ E] (L : AffineSubspace ℝ E) (V : Finset ι) (φ : ι → E)
    (hmem : ∀ v ∈ V, φ v ∈ L)
    (hφ : ∀ u : Finset ι, u ⊆ V → u.card ≤ Module.finrank ℝ L.direction + 1 →
      AffineIndependent ℝ (fun v : u => φ (v : ι)))
    {s t : Finset ι} (hs : s ⊆ V) (ht : t ⊆ V) (hst : Disjoint s t)
    (hinter : (convexHull ℝ (s.image φ : Set E) ∩ convexHull ℝ (t.image φ : Set E)).Nonempty) :
    vectorSpan ℝ (s.image φ : Set E) ⊔ vectorSpan ℝ (t.image φ : Set E) = L.direction := by
  have hsub : s ∪ t ⊆ V := Finset.union_subset hs ht
  by_cases hcard : (s ∪ t).card ≤ Module.finrank ℝ L.direction + 1
  · have hAI := (affineIndependent_image_iff (s ∪ t) φ).mp (hφ _ hsub hcard)
    have hdisj : Disjoint (s.image φ) (t.image φ) := by
      rw [Finset.disjoint_left]
      intro y hys hyt
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hys
      obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp hyt
      have heq : b = a := hAI.1 (Finset.mem_union_right s hb) (Finset.mem_union_left t ha) hba
      exact Finset.disjoint_left.mp hst ha (heq ▸ hb)
    obtain ⟨y, hy⟩ := hinter
    have hbad := convexHull_inter_subset_of_affineIndependent hAI.2
      (Finset.image_subset_image Finset.subset_union_left)
      (Finset.image_subset_image Finset.subset_union_right) hy
    rw [← Finset.coe_inter, Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.coe_empty,
      convexHull_empty] at hbad
    exact False.elim hbad
  · have hunion : (s ∪ t).Nonempty := by
      obtain ⟨y, hys, _⟩ := hinter
      by_contra h
      have hu0 := Finset.not_nonempty_iff_eq_empty.mp h
      have hs0 : s = ∅ := (Finset.union_eq_empty.mp hu0).1
      simp only [hs0, Finset.image_empty, Finset.coe_empty, convexHull_empty,
        Set.mem_empty_iff_false] at hys
    obtain ⟨v, hv⟩ := hunion
    have herase := Finset.card_erase_of_mem hv
    obtain ⟨u, hu, hucard⟩ := Finset.exists_subset_card_eq
      (show Module.finrank ℝ L.direction ≤ ((s ∪ t).erase v).card by omega)
    have hvu : v ∉ u := fun h => Finset.notMem_erase v (s ∪ t) (hu h)
    have hins : insert v u ⊆ s ∪ t := Finset.insert_subset_iff.mpr
      ⟨hv, hu.trans (Finset.erase_subset v (s ∪ t))⟩
    have hinscard : (insert v u).card = Module.finrank ℝ L.direction + 1 := by
      rw [Finset.card_insert_of_notMem hvu, hucard]
    have huAI := hφ (insert v u) (hins.trans hsub) hinscard.le
    have huSpan : affineSpan ℝ ((insert v u).image φ : Set E) = L := by
      have hrange : Set.range (fun w : (insert v u : Finset ι) => φ (w : ι)) =
          ((insert v u).image φ : Set E) := by
        ext y
        simp [eq_comm]
      rw [← hrange]
      apply huAI.affineSpan_eq_of_le_of_card_eq_finrank_add_one
      · apply affineSpan_le_of_subset_coe
        rintro y ⟨w, rfl⟩
        exact hmem w (hsub (hins w.property))
      · simpa only [Fintype.card_coe] using hinscard
    have hspan : affineSpan ℝ ((s.image φ : Set E) ∪ (t.image φ : Set E)) = L := by
      apply le_antisymm
      · apply affineSpan_le_of_subset_coe
        rintro y (hy | hy)
        · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
          exact hmem w (hs hw)
        · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
          exact hmem w (ht hw)
      · rw [← huSpan]
        apply affineSpan_mono ℝ
        intro y hy
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
        rcases Finset.mem_union.mp (hins hw) with hws | hwt
        · exact Or.inl (Finset.mem_image_of_mem φ hws)
        · exact Or.inr (Finset.mem_image_of_mem φ hwt)
    obtain ⟨y, hys, hyt⟩ := hinter
    have hdir := congrArg AffineSubspace.direction hspan
    rw [AffineSubspace.span_union, AffineSubspace.direction_sup
      (convexHull_subset_affineSpan _ hys) (convexHull_subset_affineSpan _ hyt),
      direction_affineSpan, direction_affineSpan, vsub_self,
      Submodule.span_singleton_eq_bot.mpr rfl, sup_bot_eq] at hdir
    exact hdir

open Classical in
theorem exists_small_affineIndependent_constraints_in_arrangement {κ ι η : Type*}
    [Finite κ] [Finite η] [FiniteDimensional ℝ E] (l : κ → E →ᵃ[ℝ] ℝ)
    (V : List ι) (B : Finset ι) (hV : V.Nodup) (hVB : Disjoint V.toFinset B)
    (φ₀ : ι → E) (c : η → Finset ι)
    (hfixed : ∀ j, AffineIndependent ℝ (fun w : (c j ∩ B : Finset ι) => φ₀ (w : ι)))
    (hdim : ∀ (V₁ V₂ : List ι) (v : ι), V = V₁ ++ v :: V₂ →
      ∀ j, v ∈ c j →
        (c j ∩ (B ∪ V₂.toFinset)).card ≤
          Module.finrank ℝ (arrangementDirection l (φ₀ v)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ι → E, EqOn φ φ₀ ((V.toFinset : Set ι)ᶜ) ∧
      (∀ v, dist (φ v) (φ₀ v) < ε) ∧
        (∀ v ∈ V.toFinset, φ v ∈ openCell l (signVec l (φ₀ v))) ∧
          ∀ j, AffineIndependent ℝ
            (fun w : (c j ∩ (B ∪ V.toFinset) : Finset ι) => φ (w : ι)) := by
  induction V with
  | nil =>
      refine ⟨φ₀, fun _ _ => rfl, fun _ => by simpa only [dist_self] using hε, ?_, ?_⟩
      · intro v hv
        simp at hv
      · intro j
        have heq : B ∪ ([] : List ι).toFinset = B := by
          ext x
          simp
        rw [heq]
        exact hfixed j
  | cons v V ih =>
      have hvV : v ∉ V := (List.nodup_cons.mp hV).1
      have hVtail : V.Nodup := (List.nodup_cons.mp hV).2
      have hvB : v ∉ B := by
        intro hv
        exact Finset.disjoint_left.mp hVB (by simp) hv
      have hVBtail : Disjoint V.toFinset B := by
        apply Finset.disjoint_left.mpr
        intro x hxV hxB
        exact Finset.disjoint_left.mp hVB
          (by simp only [List.toFinset_cons, Finset.mem_insert]; exact Or.inr hxV) hxB
      have hdimTail : ∀ (V₁ V₂ : List ι) (w : ι), V = V₁ ++ w :: V₂ →
          ∀ j, w ∈ c j →
            (c j ∩ (B ∪ V₂.toFinset)).card ≤
              Module.finrank ℝ (arrangementDirection l (φ₀ w)) := by
        intro V₁ V₂ w hlist j hw
        apply hdim (v :: V₁) V₂ w
        · simpa only [List.cons_append] using congrArg (v :: ·) hlist
        · exact hw
      obtain ⟨φ, hφfix, hφclose, hφcell, hφgood⟩ :=
        ih hVtail hVBtail hdimTail
      have hφv : φ v = φ₀ v := by
        apply hφfix
        simp only [Set.mem_compl_iff, Finset.mem_coe, List.mem_toFinset]
        exact hvV
      let J := {j : η // v ∈ c j}
      let s : J → Finset ι := fun j => c j ∩ (B ∪ V.toFinset)
      have hvS : ∀ j, v ∉ s j := by
        intro j hvs
        rcases Finset.mem_inter.mp hvs with ⟨_, hvUnion⟩
        rcases Finset.mem_union.mp hvUnion with hvB' | hvV'
        · exact hvB hvB'
        · exact hvV (List.mem_toFinset.mp hvV')
      have hs : ∀ j, AffineIndependent ℝ (fun w : s j => φ (w : ι)) := by
        intro j
        exact hφgood j
      have hroom : ∀ j, ¬arrangementLayer l (φ v) ≤ affineSpan ℝ (s j |>.image φ : Set E) := by
        intro j
        have hcard := hdim [] V v (by simp) j j.property
        have hcard' : (s j).card ≤ Module.finrank ℝ (arrangementDirection l (φ v)) := by
          dsimp only [s]
          rw [hφv]
          exact hcard
        exact arrangementLayer_not_le_affineSpan_of_affineIndependent l φ v (s j) (hs j) hcard'
      obtain ⟨ψ, hψfix, hψclose, hψcell, hψgood⟩ :=
        exists_small_update_affineIndependent_in_arrangement l φ v s hvS hs hroom hε
      refine ⟨ψ, ?_, ?_, ?_, ?_⟩
      · intro x hx
        change x ∉ (v :: V).toFinset at hx
        have hxv : x ≠ v := fun h =>
          hx (by simp only [List.toFinset_cons, Finset.mem_insert, h, true_or])
        have hxV : x ∉ V.toFinset := fun h =>
          hx (by simp only [List.toFinset_cons, Finset.mem_insert]; exact Or.inr h)
        exact (hψfix (by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hxv)).trans
          (hφfix (by simpa only [Set.mem_compl_iff, Finset.mem_coe] using hxV))
      · intro x
        by_cases hxv : x = v
        · subst x
          simpa only [hφv] using hψclose v
        · have hsame := hψfix (show x ∈ ({v} : Set ι)ᶜ by
            simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hxv)
          rw [hsame]
          exact hφclose x
      · intro x hx
        rw [List.toFinset_cons, Finset.mem_insert] at hx
        rcases hx with rfl | hx
        · simpa only [hφv] using hψcell
        · have hxv : x ≠ v := fun h => hvV (h ▸ List.mem_toFinset.mp hx)
          have hsame := hψfix (show x ∈ ({v} : Set ι)ᶜ by
            simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hxv)
          rw [hsame]
          exact hφcell x hx
      · intro j
        by_cases hvj : v ∈ c j
        · let q : J := ⟨j, hvj⟩
          have heq : c j ∩ (B ∪ (v :: V).toFinset) = insert v (s q) := by
            ext x
            simp only [List.toFinset_cons, Finset.mem_inter, Finset.mem_union, Finset.mem_insert,
              s, q]
            constructor
            · rintro ⟨hxc, hxB | hxv | hxV⟩
              · exact Or.inr ⟨hxc, Or.inl hxB⟩
              · exact Or.inl hxv
              · exact Or.inr ⟨hxc, Or.inr hxV⟩
            · rintro (rfl | ⟨hxc, hxB | hxV⟩)
              · exact ⟨hvj, Or.inr (Or.inl rfl)⟩
              · exact ⟨hxc, Or.inl hxB⟩
              · exact ⟨hxc, Or.inr (Or.inr hxV)⟩
          rw [heq]
          exact hψgood q
        · have heq : c j ∩ (B ∪ (v :: V).toFinset) = c j ∩ (B ∪ V.toFinset) := by
            ext x
            simp only [List.toFinset_cons, Finset.mem_inter, Finset.mem_union, Finset.mem_insert]
            constructor
            · rintro ⟨hxc, hxB | hxv | hxV⟩
              · exact ⟨hxc, Or.inl hxB⟩
              · exact False.elim (hvj (hxv ▸ hxc))
              · exact ⟨hxc, Or.inr hxV⟩
            · rintro ⟨hxc, hxB | hxV⟩
              · exact ⟨hxc, Or.inl hxB⟩
              · exact ⟨hxc, Or.inr (Or.inr hxV)⟩
          rw [heq]
          have hfun : (fun w : (c j ∩ (B ∪ V.toFinset) : Finset ι) => ψ (w : ι)) =
              fun w : (c j ∩ (B ∪ V.toFinset) : Finset ι) => φ (w : ι) := by
            funext w
            apply hψfix
            simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
            exact ne_of_mem_of_not_mem (Finset.mem_inter.mp w.property).1 hvj
          rw [hfun]
          exact hφgood j

open Classical in
theorem exists_small_vertexMap_transverse_in_arrangement {κ ι η ζ : Type*}
    [Finite κ] [Finite η] [FiniteDimensional ℝ E]
    (l : κ → E →ᵃ[ℝ] ℝ) (V : List ι) (B : Finset ι) (hV : V.Nodup)
    (hVB : Disjoint V.toFinset B) (φ₀ : ι → E) (c : η → Finset ι)
    (s t : ζ → Finset ι)
    (hfixed : ∀ j, AffineIndependent ℝ (fun w : (c j ∩ B : Finset ι) => φ₀ (w : ι)))
    (hdim : ∀ (V₁ V₂ : List ι) (v : ι), V = V₁ ++ v :: V₂ →
      ∀ j, v ∈ c j →
        (c j ∩ (B ∪ V₂.toFinset)).card ≤
          Module.finrank ℝ (arrangementDirection l (φ₀ v)))
    (hs : ∀ q, s q ⊆ B ∪ V.toFinset) (ht : ∀ q, t q ⊆ B ∪ V.toFinset)
    (hcomplete : ∀ q (u : Finset ι), u ⊆ s q ∪ t q →
      u.card ≤ Module.finrank ℝ (arrangementEnvelope l φ₀ (s q ∪ t q)).direction + 1 →
        ∃ j, c j = u)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ι → E, EqOn φ φ₀ ((V.toFinset : Set ι)ᶜ) ∧
      (∀ v, dist (φ v) (φ₀ v) < ε) ∧
        (∀ v ∈ V.toFinset, φ v ∈ openCell l (signVec l (φ₀ v))) ∧
          (∀ j, AffineIndependent ℝ
            (fun w : (c j ∩ (B ∪ V.toFinset) : Finset ι) => φ (w : ι))) ∧
            ∀ q, Disjoint (s q) (t q) →
              (convexHull ℝ ((s q).image φ : Set E) ∩
                convexHull ℝ ((t q).image φ : Set E)).Nonempty →
                vectorSpan ℝ ((s q).image φ : Set E) ⊔
                  vectorSpan ℝ ((t q).image φ : Set E) =
                    (arrangementEnvelope l φ₀ (s q ∪ t q)).direction := by
  obtain ⟨φ, hfix, hclose, hcell, hgood⟩ :=
    exists_small_affineIndependent_constraints_in_arrangement l V B hV hVB φ₀ c hfixed hdim hε
  have hcellAll : ∀ v ∈ B ∪ V.toFinset, φ v ∈ openCell l (signVec l (φ₀ v)) := by
    intro v hv
    rcases Finset.mem_union.mp hv with hvB | hvV
    · have hvnotV : v ∉ V.toFinset := fun hvV => Finset.disjoint_left.mp hVB hvV hvB
      have heq := hfix (show v ∈ ((V.toFinset : Set ι)ᶜ) by
        simpa only [Set.mem_compl_iff, Finset.mem_coe] using hvnotV)
      rw [heq]
      exact mem_openCell_signVec l (φ₀ v)
    · exact hcell v hvV
  refine ⟨φ, hfix, hclose, hcell, hgood, ?_⟩
  intro q hdisj hinter
  let U := s q ∪ t q
  have hU : U ⊆ B ∪ V.toFinset := Finset.union_subset (hs q) (ht q)
  apply vectorSpan_sup_eq_direction_of_affineIndependent_subsets
    (arrangementEnvelope l φ₀ U) U φ
  · intro v hv
    exact mem_arrangementEnvelope_of_mem_openCell l φ₀ φ hv (hcellAll v (hU hv))
  · intro u hu hcard
    obtain ⟨j, hj⟩ := hcomplete q u hu hcard
    have huTotal : u ⊆ B ∪ V.toFinset := hu.trans hU
    have heq : c j ∩ (B ∪ V.toFinset) = u := by
      rw [hj]
      exact Finset.inter_eq_left.mpr huTotal
    rw [← heq]
    exact hgood j
  · exact Finset.subset_union_left
  · exact Finset.subset_union_right
  · exact hdisj
  · exact hinter

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ArrangementGeneralPosition.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ArrangementGeneralPositionDimension.lean ======
section


open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem dimH_iUnion_lt_of_finite {X ι : Type*} [EMetricSpace X] [Finite ι] {s : ι → Set X}
    {c : ENNReal} (hc : 0 < c) (hs : ∀ i, dimH (s i) < c) : dimH (⋃ i, s i) < c := by
  cases nonempty_fintype ι
  rw [dimH_iUnion]
  exact lt_of_le_of_lt
    (iSup_le fun i => Finset.le_sup (f := fun i => dimH (s i)) (Finset.mem_univ i))
    ((Finset.sup_lt_iff (lt_of_le_of_lt bot_le hc)).mpr fun i _ => hs i)

theorem dimH_biUnion_inter_lt {X κ : Type*} [EMetricSpace X] {K : Set κ} (hK : K.Finite)
    (B : κ → Set X) (L : Set X) {c : ENNReal} (hc : 0 < c)
    (hB : ∀ k ∈ K, dimH (B k ∩ L) < c) : dimH ((⋃ k ∈ K, B k) ∩ L) < c := by
  have : Finite K := hK.to_subtype
  rw [iUnion₂_inter, biUnion_eq_iUnion]
  exact dimH_iUnion_lt_of_finite hc fun k => hB k k.2

theorem exists_dimH_inter_lt_forall_of_finite {X κ : Type*} [EMetricSpace X] {K : Set κ}
    (hK : K.Finite) (L : Set X) {c : ENNReal} (hc : 0 < c) (P : κ → X → Prop)
    (h : ∀ k ∈ K, ∃ B : Set X, dimH (B ∩ L) < c ∧ ∀ x ∈ L, x ∉ B → P k x) :
    ∃ B : Set X, dimH (B ∩ L) < c ∧ ∀ x ∈ L, x ∉ B → ∀ k ∈ K, P k x := by
  choose! B hB hP using h
  refine ⟨⋃ k ∈ K, B k, dimH_biUnion_inter_lt hK B L hc hB, fun x hx hxB k hk => ?_⟩
  exact hP k hk x hx fun hxk => hxB (mem_biUnion hk hxk)

theorem dimH_inter_lt_of_finrank_direction_lt [FiniteDimensional ℝ E]
    {L A : AffineSubspace ℝ E}
    (h : Module.finrank ℝ A.direction < Module.finrank ℝ L.direction) :
    dimH ((A : Set E) ∩ L) < Module.finrank ℝ L.direction := by
  rcases (A : Set E).eq_empty_or_nonempty with hA | hA
  · rw [hA, empty_inter, dimH_empty]
    exact_mod_cast (Nat.zero_le _).trans_lt h
  · calc dimH ((A : Set E) ∩ L) ≤ dimH (A : Set E) := dimH_mono inter_subset_left
      _ = Module.finrank ℝ (vectorSpan ℝ (A : Set E)) :=
        Real.Convex.dimH_eq_finrank_vectorSpan A.convex hA
      _ < Module.finrank ℝ L.direction := by
        rw [← AffineSubspace.direction_eq_vectorSpan]
        exact_mod_cast h

theorem dimH_inter_lt_of_not_le [FiniteDimensional ℝ E] {L A : AffineSubspace ℝ E}
    (hL : 0 < Module.finrank ℝ L.direction) (h : ¬L ≤ A) :
    dimH ((A : Set E) ∩ L) < Module.finrank ℝ L.direction := by
  have hrank : Module.finrank ℝ (A ⊓ L).direction < Module.finrank ℝ L.direction := by
    rcases (((A ⊓ L : AffineSubspace ℝ E)) : Set E).eq_empty_or_nonempty with he | ⟨p, hp⟩
    · rw [(AffineSubspace.coe_eq_bot_iff _).mp he, AffineSubspace.direction_bot, finrank_bot]
      exact hL
    · rw [AffineSubspace.direction_inf_of_mem_inf hp]
      refine lt_of_le_of_ne (Submodule.finrank_mono inf_le_right) fun heq => h ?_
      have hdir : A.direction ⊓ L.direction = L.direction :=
        Submodule.eq_of_le_of_finrank_eq inf_le_right heq
      have hle : L.direction ≤ A.direction := by
        rw [← hdir]
        exact inf_le_left
      obtain ⟨hpA, hpL⟩ := (AffineSubspace.mem_inf_iff p A L).mp hp
      intro q hq
      have hqp : q -ᵥ p ∈ A.direction := hle (AffineSubspace.vsub_mem_direction hq hpL)
      have hmem := AffineSubspace.vadd_mem_of_mem_direction hqp hpA
      rwa [vsub_vadd] at hmem
  have heq : (A : Set E) ∩ L = ((A ⊓ L : AffineSubspace ℝ E) : Set E) ∩ L := by
    ext q
    simp only [mem_inter_iff, SetLike.mem_coe, AffineSubspace.mem_inf_iff]
    tauto
  rw [heq]
  exact dimH_inter_lt_of_finrank_direction_lt hrank

theorem exists_mem_inter_notMem_of_dimH_inter_lt [FiniteDimensional ℝ E]
    (L : AffineSubspace ℝ E) {x₀ : E} (hx₀ : x₀ ∈ L) {U : Set E} (hU : U ∈ 𝓝 x₀) {B : Set E}
    (hB : dimH (B ∩ L) < Module.finrank ℝ L.direction) : ∃ x ∈ L, x ∈ U ∧ x ∉ B := by
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
  have hconv : Convex ℝ ((L : Set E) ∩ ball x₀ r) := L.convex.inter (convex_ball x₀ r)
  have hx₀s : x₀ ∈ (L : Set E) ∩ ball x₀ r := ⟨hx₀, mem_ball_self hr⟩
  have hspan : vectorSpan ℝ ((L : Set E) ∩ ball x₀ r) = L.direction := by
    refine le_antisymm ?_ fun v hv => ?_
    · rw [AffineSubspace.direction_eq_vectorSpan]
      exact vectorSpan_mono ℝ inter_subset_left
    · by_cases hv0 : v = 0
      · rw [hv0]
        exact Submodule.zero_mem _
      have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      obtain ⟨c, hc⟩ : ∃ c : ℝ, c = r / (2 * ‖v‖) := ⟨_, rfl⟩
      have hcpos : 0 < c := by
        rw [hc]
        positivity
      have hcv : c * ‖v‖ = r / 2 := by
        rw [hc]
        field_simp
      have hmem : c • v +ᵥ x₀ ∈ (L : Set E) ∩ ball x₀ r := by
        refine ⟨AffineSubspace.vadd_mem_of_mem_direction (L.direction.smul_mem c hv) hx₀, ?_⟩
        rw [mem_ball, dist_eq_norm, vadd_eq_add, add_sub_cancel_right, norm_smul,
          Real.norm_eq_abs, abs_of_pos hcpos, hcv]
        linarith
      have h1 := vsub_mem_vectorSpan ℝ hmem hx₀s
      rw [vadd_vsub] at h1
      have h2 := (vectorSpan ℝ ((L : Set E) ∩ ball x₀ r)).smul_mem c⁻¹ h1
      rwa [smul_smul, inv_mul_cancel₀ hcpos.ne', one_smul] at h2
  have hdim : dimH ((L : Set E) ∩ ball x₀ r) = Module.finrank ℝ L.direction := by
    rw [Real.Convex.dimH_eq_finrank_vectorSpan hconv ⟨x₀, hx₀s⟩, hspan]
  by_contra hcon
  push Not at hcon
  have hsub : (L : Set E) ∩ ball x₀ r ⊆ B ∩ L := fun x hx => ⟨hcon x hx.1 (hrU hx.2), hx.1⟩
  have hle := dimH_mono hsub
  rw [hdim] at hle
  exact absurd hB (not_lt.mpr hle)

theorem exists_mem_openCell_notMem_affineSubspaces_notMem_ranges {κ ι η F : Type*} [Finite κ]
    [Finite ι] [Finite η] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (l : κ → E →ᵃ[ℝ] ℝ) (A : ι → AffineSubspace ℝ E)
    (f : η → F → E) (x : E) (hA : ∀ i, ¬arrangementLayer l x ≤ A i)
    (hf : ∀ j, ContDiff ℝ 1 (f j))
    (hF : Module.finrank ℝ F < Module.finrank ℝ (arrangementDirection l x))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ openCell l (signVec l x), dist y x < ε ∧ (∀ i, y ∉ A i) ∧
      ∀ j, y ∉ range (f j) := by
  have hLdir : (arrangementLayer l x).direction = arrangementDirection l x :=
    direction_arrangementLayer l x
  have hm : 0 < Module.finrank ℝ (arrangementLayer l x).direction := by
    rw [hLdir]
    omega
  obtain ⟨V, hV, hVcell⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    (openCell_mem_nhdsWithin_arrangementLayer l x)
  have hpos : (0 : ENNReal) < Module.finrank ℝ (arrangementLayer l x).direction := by
    exact_mod_cast hm
  have hB : dimH (((⋃ i, (A i : Set E)) ∪ ⋃ j, range (f j)) ∩ arrangementLayer l x) <
      Module.finrank ℝ (arrangementLayer l x).direction := by
    rw [union_inter_distrib_right, dimH_union, max_lt_iff, iUnion_inter, iUnion_inter]
    refine ⟨dimH_iUnion_lt_of_finite hpos fun i => dimH_inter_lt_of_not_le hm (hA i),
      dimH_iUnion_lt_of_finite hpos fun j => ?_⟩
    calc dimH (range (f j) ∩ arrangementLayer l x) ≤ dimH (range (f j)) :=
          dimH_mono inter_subset_left
      _ ≤ Module.finrank ℝ F := ((hf j).differentiable one_ne_zero).dimH_range_le
      _ < Module.finrank ℝ (arrangementLayer l x).direction := by
          rw [hLdir]
          exact_mod_cast hF
  obtain ⟨y, hyL, hyU, hyB⟩ := exists_mem_inter_notMem_of_dimH_inter_lt
    (arrangementLayer l x) (self_mem_arrangementLayer l x)
    (Filter.inter_mem hV (ball_mem_nhds x hε)) hB
  exact ⟨y, hVcell ⟨hyU.1, hyL⟩, mem_ball.mp hyU.2,
    fun i hi => hyB (Or.inl (mem_iUnion.mpr ⟨i, hi⟩)),
    fun j hj => hyB (Or.inr (mem_iUnion.mpr ⟨j, hj⟩))⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ArrangementGeneralPositionDimension.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/RuledSurfaceOfPlanePencils.lean ======
section


open Set Matrix

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem dotProduct_cross_eq_zero_of_mem_affineSpan_triple {z a b x : Fin 3 → ℝ}
    (hx : x ∈ affineSpan ℝ {z, a, b}) : (x - z) ⬝ᵥ ((a - z) ⨯₃ (b - z)) = 0 := by
  have hz : z ∈ ({z, a, b} : Set (Fin 3 → ℝ)) := mem_insert z _
  have hdir : x -ᵥ z ∈ vectorSpan ℝ ({z, a, b} : Set (Fin 3 → ℝ)) := by
    rw [← direction_affineSpan]
    exact AffineSubspace.vsub_mem_direction hx (subset_affineSpan ℝ _ hz)
  rw [vectorSpan_eq_span_vsub_set_right ℝ hz, vsub_eq_sub] at hdir
  refine Submodule.span_induction (p := fun w _ => w ⬝ᵥ ((a - z) ⨯₃ (b - z)) = 0)
    ?_ ?_ ?_ ?_ hdir
  · rintro w ⟨q, hq, rfl⟩
    rcases hq with rfl | rfl | rfl
    · simp
    · change (q - z) ⬝ᵥ _ = 0
      exact dot_self_cross _ _
    · change (q - z) ⬝ᵥ _ = 0
      exact dot_cross_self _ _
  · exact zero_dotProduct _
  · intro u v _ _ hu hv
    rw [add_dotProduct, hu, hv, add_zero]
  · intro c u _ hu
    rw [smul_dotProduct, hu, smul_zero]

theorem mem_affineSpan_pair_of_cross_eq_zero {z a b : Fin 3 → ℝ} (hab : a ≠ b)
    (h : (a - z) ⨯₃ (b - z) = 0) : z ∈ line[ℝ, a, b] := by
  have hdep : ¬LinearIndependent ℝ ![a - z, b - z] := by
    rw [← crossProduct_ne_zero_iff_linearIndependent, not_not]
    exact h
  rw [LinearIndependent.pair_iff] at hdep
  push Not at hdep
  obtain ⟨s, t, hst, hne⟩ := hdep
  have hsum : s + t ≠ 0 := by
    intro h0
    have ht : t = -s := by linarith
    have hs : s • (a - b) = 0 := by
      rw [ht] at hst
      linear_combination (norm := module) hst
    rcases smul_eq_zero.mp hs with h1 | h1
    · exact hne h1 (by rw [ht, h1, neg_zero])
    · exact hab (sub_eq_zero.mp h1)
  have hc : (s + t) * (t / (s + t)) = t := by field_simp
  have hz : z = AffineMap.lineMap a b (t / (s + t)) := by
    rw [AffineMap.lineMap_apply_module']
    apply smul_right_injective (Fin 3 → ℝ) hsum
    change (s + t) • z = (s + t) • ((t / (s + t)) • (b - a) + a)
    rw [smul_add, smul_smul, hc]
    linear_combination (norm := module) -hst
  rw [hz]
  exact AffineMap.lineMap_mem_affineSpan_pair _ _ _

theorem mem_of_mem_affineSpan_triple_inter {z a₁ a₂ b₁ b₂ x : Fin 3 → ℝ} (ha : a₁ ≠ a₂)
    (hb : b₁ ≠ b₂) (hb₁ : b₁ ∉ line[ℝ, a₁, a₂]) (hxa : x ∈ affineSpan ℝ {z, a₁, a₂})
    (hxb : x ∈ affineSpan ℝ {z, b₁, b₂}) :
    x ∈ line[ℝ, a₁, a₂] ∨ x ∈ line[ℝ, b₁, b₂] ∨ x ∈ affineSpan ℝ {a₁, a₂, b₁} ∨
      ∃ s : ℝ, x = z + s • (((a₁ - z) ⨯₃ (a₂ - z)) ⨯₃ ((b₁ - z) ⨯₃ (b₂ - z))) := by
  have h₁ := dotProduct_cross_eq_zero_of_mem_affineSpan_triple hxa
  have h₂ := dotProduct_cross_eq_zero_of_mem_affineSpan_triple hxb
  by_cases hn₁ : (a₁ - z) ⨯₃ (a₂ - z) = 0
  · left
    have hz := mem_affineSpan_pair_of_cross_eq_zero ha hn₁
    refine (affineSpan_le.mpr ?_) hxa
    rintro q (rfl | rfl | rfl)
    · exact hz
    · exact left_mem_affineSpan_pair ℝ _ _
    · exact right_mem_affineSpan_pair ℝ _ _
  by_cases hn₂ : (b₁ - z) ⨯₃ (b₂ - z) = 0
  · right
    left
    have hz := mem_affineSpan_pair_of_cross_eq_zero hb hn₂
    refine (affineSpan_le.mpr ?_) hxb
    rintro q (rfl | rfl | rfl)
    · exact hz
    · exact left_mem_affineSpan_pair ℝ _ _
    · exact right_mem_affineSpan_pair ℝ _ _
  right
  right
  by_cases hN : ((a₁ - z) ⨯₃ (a₂ - z)) ⨯₃ ((b₁ - z) ⨯₃ (b₂ - z)) = 0
  · left
    set n₁ := (a₁ - z) ⨯₃ (a₂ - z) with hn₁def
    set n₂ := (b₁ - z) ⨯₃ (b₂ - z) with hn₂def
    have hdep : ¬LinearIndependent ℝ ![n₁, n₂] := by
      rw [← crossProduct_ne_zero_iff_linearIndependent, not_not]
      exact hN
    rw [LinearIndependent.pair_iff' hn₁] at hdep
    push Not at hdep
    obtain ⟨c, hc⟩ := hdep
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hc
      exact hn₂ hc.symm
    have hv₁ : (b₁ - z) ⬝ᵥ n₁ = 0 := by
      have h := dot_self_cross (b₁ - z) (b₂ - z)
      rw [← hn₂def, ← hc, dotProduct_smul, smul_eq_mul] at h
      exact (mul_eq_zero.mp h).resolve_left hc0
    have hu₁ : (a₁ - z) ⬝ᵥ n₁ = 0 := dot_self_cross _ _
    have hu₂ : (a₂ - z) ⬝ᵥ n₁ = 0 := dot_cross_self _ _
    let f : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun y => y ⬝ᵥ n₁
        map_add' := fun u v => add_dotProduct u v n₁
        map_smul' := fun r u => smul_dotProduct r u n₁ }
    have hfn : f n₁ ≠ 0 := by
      change n₁ ⬝ᵥ n₁ ≠ 0
      exact fun h => hn₁ (dotProduct_self_eq_zero.mp h)
    have hrange : LinearMap.range f = ⊤ := by
      refine eq_top_iff.mpr fun r _ => ⟨(r / f n₁) • n₁, ?_⟩
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ r hfn]
    have hker : Module.finrank ℝ (LinearMap.ker f) = 2 := by
      have h := LinearMap.finrank_range_add_finrank_ker f
      rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h
      omega
    have hP : a₂ - a₁ ∈ LinearMap.ker f := by
      change (a₂ - a₁) ⬝ᵥ n₁ = 0
      have heq : a₂ - a₁ = (a₂ - z) - (a₁ - z) := by abel
      rw [heq, sub_dotProduct, hu₂, hu₁, sub_zero]
    have hQ : b₁ - a₁ ∈ LinearMap.ker f := by
      change (b₁ - a₁) ⬝ᵥ n₁ = 0
      have heq : b₁ - a₁ = (b₁ - z) - (a₁ - z) := by abel
      rw [heq, sub_dotProduct, hv₁, hu₁, sub_zero]
    have hy : x - a₁ ∈ LinearMap.ker f := by
      change (x - a₁) ⬝ᵥ n₁ = 0
      have heq : x - a₁ = (x - z) - (a₁ - z) := by abel
      rw [heq, sub_dotProduct, h₁, hu₁, sub_zero]
    have hind : LinearIndependent ℝ ![a₂ - a₁, b₁ - a₁] := by
      rw [LinearIndependent.pair_iff]
      intro s t hst
      by_cases ht : t = 0
      · rw [ht, zero_smul, add_zero] at hst
        refine ⟨(smul_eq_zero.mp hst).resolve_right (sub_ne_zero.mpr ha.symm), ht⟩
      · exfalso
        apply hb₁
        have hb₁eq : b₁ = AffineMap.lineMap a₁ a₂ (-(s / t)) := by
          rw [AffineMap.lineMap_apply_module']
          apply smul_right_injective (Fin 3 → ℝ) ht
          change t • b₁ = t • ((-(s / t)) • (a₂ - a₁) + a₁)
          have hts : t * (-(s / t)) = -s := by field_simp
          rw [smul_add, smul_smul, hts]
          linear_combination (norm := module) hst
        rw [hb₁eq]
        exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
    have hspan : Submodule.span ℝ (range ![a₂ - a₁, b₁ - a₁]) = LinearMap.ker f := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_le]
        rintro q ⟨i, rfl⟩
        fin_cases i
        · exact hP
        · exact hQ
      · rw [finrank_span_eq_card hind, hker, Fintype.card_fin]
    rw [← hspan, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, union_empty,
      singleton_union, Submodule.mem_span_pair] at hy
    obtain ⟨α, β, hαβ⟩ := hy
    have hdir : α • (a₂ - a₁) + β • (b₁ - a₁) ∈
        (affineSpan ℝ ({a₁, a₂, b₁} : Set (Fin 3 → ℝ))).direction := by
      rw [direction_affineSpan]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
      · exact vsub_mem_vectorSpan ℝ (by simp) (by simp)
      · exact vsub_mem_vectorSpan ℝ (by simp) (by simp)
    have hmem := AffineSubspace.vadd_mem_of_mem_direction hdir
      (subset_affineSpan ℝ ({a₁, a₂, b₁} : Set (Fin 3 → ℝ)) (mem_insert a₁ _))
    rw [hαβ, vadd_eq_add, sub_add_cancel] at hmem
    exact hmem
  · right
    set N := ((a₁ - z) ⨯₃ (a₂ - z)) ⨯₃ ((b₁ - z) ⨯₃ (b₂ - z)) with hNdef
    have hcr : N ⨯₃ (x - z) = 0 := by
      rw [← cross_anticomm, hNdef, cross_cross_eq_smul_sub_smul', h₂, dotProduct_comm, h₁,
        zero_smul, zero_smul, sub_zero, neg_zero]
    have hdep : ¬LinearIndependent ℝ ![N, x - z] := by
      rw [← crossProduct_ne_zero_iff_linearIndependent, not_not]
      exact hcr
    rw [LinearIndependent.pair_iff' hN] at hdep
    push Not at hdep
    obtain ⟨s, hs⟩ := hdep
    exact ⟨s, by rw [hs]; abel⟩

theorem exists_contDiff_of_mem_affineSpan_triple_inter
    (p d a₁ a₂ b₁ b₂ : EuclideanSpace ℝ (Fin 3)) (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂)
    (hb₁ : b₁ ∉ line[ℝ, a₁, a₂]) :
    ∃ f : ℝ × ℝ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ 1 f ∧
      ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)),
        x ∈ affineSpan ℝ {p + t • d, a₁, a₂} → x ∈ affineSpan ℝ {p + t • d, b₁, b₂} →
          x ∈ line[ℝ, a₁, a₂] ∨ x ∈ line[ℝ, b₁, b₂] ∨ x ∈ affineSpan ℝ {a₁, a₂, b₁} ∨
            x ∈ range f := by
  let e := EuclideanSpace.equiv (Fin 3) ℝ
  let A : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] (Fin 3 → ℝ) := e.toLinearEquiv.toLinearMap.toAffineMap
  let A' : (Fin 3 → ℝ) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    e.symm.toLinearEquiv.toLinearMap.toAffineMap
  have hmap : ∀ {S : Set (EuclideanSpace ℝ (Fin 3))} {x : EuclideanSpace ℝ (Fin 3)},
      x ∈ affineSpan ℝ S → e x ∈ affineSpan ℝ (e '' S) := by
    intro S x hx
    have h := AffineSubspace.mem_map_of_mem A hx
    rw [AffineSubspace.map_span] at h
    exact h
  have hmap' : ∀ {S : Set (Fin 3 → ℝ)} {x : Fin 3 → ℝ},
      x ∈ affineSpan ℝ S → e.symm x ∈ affineSpan ℝ (e.symm '' S) := by
    intro S x hx
    have h := AffineSubspace.mem_map_of_mem A' hx
    rw [AffineSubspace.map_span] at h
    exact h
  have hback : ∀ (S : Set (EuclideanSpace ℝ (Fin 3))) (x : EuclideanSpace ℝ (Fin 3)),
      e x ∈ affineSpan ℝ (e '' S) → x ∈ affineSpan ℝ S := by
    intro S x hx
    have h := hmap' hx
    rwa [e.symm_apply_apply, ← image_comp, show e.symm ∘ e = id from funext e.symm_apply_apply,
      image_id] at h
  let C : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    LinearMap.toContinuousLinearMap
      ((LinearMap.toContinuousLinearMap : ((Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) ≃ₗ[ℝ] _).toLinearMap
        ∘ₗ crossProduct)
  have hC : ∀ u v : Fin 3 → ℝ, C u v = u ⨯₃ v := fun _ _ => rfl
  let z : ℝ → Fin 3 → ℝ := fun t => e (p + t • d)
  let g : ℝ × ℝ → Fin 3 → ℝ := fun ts =>
    z ts.1 + ts.2 • C (C (e a₁ - z ts.1) (e a₂ - z ts.1)) (C (e b₁ - z ts.1) (e b₂ - z ts.1))
  have hz : ContDiff ℝ 1 fun ts : ℝ × ℝ => z ts.1 :=
    e.contDiff.comp (contDiff_const.add (contDiff_fst.smul contDiff_const))
  have hsub : ∀ q : EuclideanSpace ℝ (Fin 3), ContDiff ℝ 1 fun ts : ℝ × ℝ => e q - z ts.1 :=
    fun q => contDiff_const.sub hz
  have hcross : ∀ {u v : ℝ × ℝ → Fin 3 → ℝ}, ContDiff ℝ 1 u → ContDiff ℝ 1 v →
      ContDiff ℝ 1 fun ts => C (u ts) (v ts) :=
    fun hu hv => (C.contDiff.comp hu).clm_apply hv
  have hg : ContDiff ℝ 1 g :=
    hz.add (contDiff_snd.smul (hcross (hcross (hsub a₁) (hsub a₂)) (hcross (hsub b₁) (hsub b₂))))
  refine ⟨fun ts => e.symm (g ts), e.symm.contDiff.comp hg, fun t x hxa hxb => ?_⟩
  have hxa' : e x ∈ affineSpan ℝ {z t, e a₁, e a₂} := by
    have h := hmap hxa
    rwa [image_insert_eq, image_insert_eq, image_singleton] at h
  have hxb' : e x ∈ affineSpan ℝ {z t, e b₁, e b₂} := by
    have h := hmap hxb
    rwa [image_insert_eq, image_insert_eq, image_singleton] at h
  have hb₁' : e b₁ ∉ line[ℝ, e a₁, e a₂] := by
    intro h
    apply hb₁
    apply hback
    rwa [image_insert_eq, image_singleton]
  rcases mem_of_mem_affineSpan_triple_inter (e.injective.ne ha) (e.injective.ne hb) hb₁' hxa'
      hxb' with h | h | h | ⟨s, hs⟩
  · left
    apply hback
    rwa [image_insert_eq, image_singleton]
  · right
    left
    apply hback
    rwa [image_insert_eq, image_singleton]
  · right
    right
    left
    apply hback
    rwa [image_insert_eq, image_insert_eq, image_singleton]
  · right
    right
    right
    refine ⟨(t, s), ?_⟩
    change e.symm (g (t, s)) = x
    rw [← e.symm_apply_apply x, hs]
    rfl

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/RuledSurfaceOfPlanePencils.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/GenericPlacementSteps.lean ======
section


open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

section Affine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}

theorem sum_smul_mem_affineSpan_image {s : Finset ι} {w : ι → ℝ} (hw : ∑ u ∈ s, w u = 1)
    (ψ : ι → E) : ∑ u ∈ s, w u • ψ u ∈ affineSpan ℝ (ψ '' ↑s) := by
  have h := affineCombination_mem_affineSpan_image hw (s' := (s : Set ι))
    (fun i hi hni => (hni hi).elim) ψ
  rwa [Finset.affineCombination_eq_linear_combination s ψ w hw] at h

theorem mem_affineSpan_insert_image_erase_of_sum_smul [DecidableEq ι] {α : Finset ι} {v : ι}
    (hv : v ∈ α) {w : ι → ℝ} (hw : ∑ u ∈ α, w u = 1) (hwv : w v ≠ 0) (ψ : ι → E) :
    ψ v ∈ affineSpan ℝ (insert (∑ u ∈ α, w u • ψ u) (ψ '' ↑(α.erase v))) := by
  set z := ∑ u ∈ α, w u • ψ u with hz
  have hsplit : z = w v • ψ v + ∑ u ∈ α.erase v, w u • ψ u :=
    (Finset.add_sum_erase α (fun u => w u • ψ u) hv).symm
  have hsum : ∑ u ∈ α.erase v, w u = 1 - w v := by
    rw [← hw, ← Finset.add_sum_erase α w hv]
    ring
  have key : ∑ u ∈ α.erase v, w u • (z - ψ u) = w v • (ψ v - z) := by
    rw [Finset.sum_congr rfl (fun u _ => smul_sub (w u) z (ψ u)), Finset.sum_sub_distrib,
      ← Finset.sum_smul, hsum, smul_sub]
    linear_combination (norm := module) hsplit
  have hdir : ψ v -ᵥ z ∈ (affineSpan ℝ (insert z (ψ '' ↑(α.erase v)))).direction := by
    rw [direction_affineSpan, vsub_eq_sub, ← inv_smul_smul₀ hwv (ψ v - z), ← key]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun u hu => Submodule.smul_mem _ _ ?_)
    exact vsub_mem_vectorSpan ℝ (mem_insert z _) (mem_insert_of_mem z (mem_image_of_mem ψ hu))
  have hz' : z ∈ affineSpan ℝ (insert z (ψ '' ↑(α.erase v))) :=
    subset_affineSpan ℝ _ (mem_insert z _)
  have h := AffineSubspace.vadd_mem_of_mem_direction hdir hz'
  rwa [vsub_vadd] at h

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem image_update_eq_insert_image_erase [DecidableEq ι] {α : Finset ι} {v : ι} (hv : v ∈ α)
    (φ : ι → E) (y : E) : Function.update φ v y '' ↑α = insert y (φ '' ↑(α.erase v)) := by
  conv_lhs => rw [← Finset.insert_erase hv]
  rw [Finset.coe_insert, image_insert_eq, Function.update_self]
  congr 1
  exact image_congr fun u hu => Function.update_of_ne (Finset.ne_of_mem_erase hu) y φ

theorem inter_subsingleton_of_not_le [FiniteDimensional ℝ E] {S A : AffineSubspace ℝ E}
    (hS : Module.finrank ℝ S.direction ≤ 1) (h : ¬S ≤ A) : ((S : Set E) ∩ A).Subsingleton := by
  rintro z₁ ⟨hz₁S, hz₁A⟩ z₂ ⟨hz₂S, hz₂A⟩
  by_contra hne
  apply h
  have hle : line[ℝ, z₁, z₂] ≤ S :=
    affineSpan_le.mpr (insert_subset hz₁S (singleton_subset_iff.mpr hz₂S))
  have heq : line[ℝ, z₁, z₂] = S := by
    refine AffineSubspace.eq_of_direction_eq_of_nonempty_of_le ?_
      ⟨z₁, left_mem_affineSpan_pair ℝ _ _⟩ hle
    apply Submodule.eq_of_le_of_finrank_le (AffineSubspace.direction_le hle)
    rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.mpr hne)]
    exact hS
  rw [← heq]
  exact affineSpan_le.mpr (insert_subset hz₁A (singleton_subset_iff.mpr hz₂A))

theorem finrank_direction_inf_lt_of_not_le [FiniteDimensional ℝ E] {A P : AffineSubspace ℝ E}
    (hA : 0 < Module.finrank ℝ A.direction) (h : ¬A ≤ P) :
    Module.finrank ℝ (P ⊓ A).direction < Module.finrank ℝ A.direction := by
  rcases (((P ⊓ A : AffineSubspace ℝ E)) : Set E).eq_empty_or_nonempty with he | ⟨p, hp⟩
  · rw [(AffineSubspace.coe_eq_bot_iff _).mp he, AffineSubspace.direction_bot, finrank_bot]
    exact hA
  · rw [AffineSubspace.direction_inf_of_mem_inf hp]
    refine lt_of_le_of_ne (Submodule.finrank_mono inf_le_right) fun heq => h ?_
    have hdir : P.direction ⊓ A.direction = A.direction :=
      Submodule.eq_of_le_of_finrank_eq inf_le_right heq
    have hle : A.direction ≤ P.direction := by
      rw [← hdir]
      exact inf_le_left
    obtain ⟨hpP, hpA⟩ := (AffineSubspace.mem_inf_iff p P A).mp hp
    intro q hq
    have hqp : q -ᵥ p ∈ P.direction := hle (AffineSubspace.vsub_mem_direction hq hpA)
    have hmem := AffineSubspace.vadd_mem_of_mem_direction hqp hpP
    rwa [vsub_vadd] at hmem

theorem finrank_direction_affineSpan_image_lt_card {s : Finset ι} (hs : s.Nonempty) (ψ : ι → E) :
    Module.finrank ℝ (affineSpan ℝ (ψ '' ↑s)).direction < s.card := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, s.card = n + 1 := ⟨s.card - 1, by have := hs.card_pos; omega⟩
  rw [direction_affineSpan, ← Finset.coe_image]
  have h := finrank_vectorSpan_image_finset_le (k := ℝ) ψ s hn
  omega

theorem eq_of_le_of_finrank_direction_le [FiniteDimensional ℝ E] {A B : AffineSubspace ℝ E}
    (hle : A ≤ B) (hA : (A : Set E).Nonempty)
    (hrank : Module.finrank ℝ B.direction ≤ Module.finrank ℝ A.direction) : A = B :=
  AffineSubspace.eq_of_direction_eq_of_nonempty_of_le
    (Submodule.eq_of_le_of_finrank_le (AffineSubspace.direction_le hle) hrank) hA hle

end Affine

section Steps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [DecidableEq ι]

omit [FiniteDimensional ℝ E] in
theorem exists_affineSubspace_sum_smul_notMem_of_inter_subsingleton {α β : Finset ι} {v : ι}
    (hvα : v ∈ α) (hvβ : v ∉ β) (φ : ι → E) (S : AffineSubspace ℝ E)
    (hS : ((S : Set E) ∩ affineSpan ℝ (φ '' ↑β)).Subsingleton) :
    ∃ B : AffineSubspace ℝ E, Module.finrank ℝ B.direction < α.card ∧
      ∀ x, x ∉ B → ∀ w w' : ι → ℝ, (∀ u ∈ α, 0 < w u) → ∑ u ∈ α, w u = 1 →
        ∑ u ∈ β, w' u = 1 →
        ∑ u ∈ α, w u • Function.update φ v x u = ∑ u ∈ β, w' u • Function.update φ v x u →
          ∑ u ∈ α, w u • Function.update φ v x u ∉ S := by
  have hβeq : ∀ (x : E) (w' : ι → ℝ),
      ∑ u ∈ β, w' u • Function.update φ v x u = ∑ u ∈ β, w' u • φ u := fun x w' =>
    Finset.sum_congr rfl fun u hu => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hu hvβ)]
  by_cases h : ∃ z₀, z₀ ∈ (S : Set E) ∩ affineSpan ℝ (φ '' ↑β)
  · obtain ⟨z₀, hz₀⟩ := h
    refine ⟨affineSpan ℝ (Function.update φ v z₀ '' ↑α),
      finrank_direction_affineSpan_image_lt_card ⟨v, hvα⟩ _, ?_⟩
    intro x hx w w' hw hw1 hw'1 heq hzS
    apply hx
    have hz : ∑ u ∈ α, w u • Function.update φ v x u = z₀ := by
      refine hS ⟨hzS, ?_⟩ hz₀
      rw [heq, hβeq]
      exact sum_smul_mem_affineSpan_image hw'1 φ
    have hmem := mem_affineSpan_insert_image_erase_of_sum_smul hvα hw1 (hw v hvα).ne'
      (Function.update φ v x)
    rw [hz, Function.update_self] at hmem
    rw [image_update_eq_insert_image_erase hvα]
    have himg : Function.update φ v x '' ↑(α.erase v) = φ '' ↑(α.erase v) :=
      image_congr fun u hu => Function.update_of_ne (Finset.ne_of_mem_erase hu) x φ
    rwa [himg] at hmem
  · refine ⟨⊥, ?_, fun x _ w w' _ _ hw'1 heq hzS => h ⟨_, hzS, ?_⟩⟩
    · rw [AffineSubspace.direction_bot, finrank_bot]
      exact Finset.card_pos.mpr ⟨v, hvα⟩
    · rw [heq, hβeq]
      exact sum_smul_mem_affineSpan_image hw'1 φ

omit [FiniteDimensional ℝ E] in
theorem affineIndependent_update_of_notMem_affineSpan_erase {s : Finset ι} {v : ι} (hv : v ∈ s)
    {φ : ι → E} (hs : AffineIndependent ℝ (fun u : (s.erase v) => φ u)) {x : E}
    (hx : x ∉ affineSpan ℝ (φ '' ↑(s.erase v))) :
    AffineIndependent ℝ (fun u : s => Function.update φ v x u) := by
  classical
  have hold := (affineIndependent_image_iff (s.erase v) φ).mp hs
  have himg : s.image (Function.update φ v x) = insert x ((s.erase v).image φ) := by
    conv_lhs => rw [← Finset.insert_erase hv]
    rw [Finset.image_insert, Function.update_self]
    congr 1
    exact Finset.image_congr fun u hu => Function.update_of_ne (Finset.ne_of_mem_erase hu) x φ
  have hneq : ∀ u ∈ s.erase v, x ≠ φ u := fun u hu h =>
    hx (h ▸ subset_affineSpan ℝ _ (mem_image_of_mem φ hu))
  apply (affineIndependent_image_iff s (Function.update φ v x)).mpr
  refine ⟨?_, ?_⟩
  · intro a ha b hb hab
    by_cases hav : a = v
    · by_cases hbv : b = v
      · exact hav.trans hbv.symm
      · rw [hav, Function.update_self, Function.update_of_ne hbv] at hab
        exact (hneq b (Finset.mem_erase.mpr ⟨hbv, hb⟩) hab).elim
    · by_cases hbv : b = v
      · rw [hbv, Function.update_self, Function.update_of_ne hav] at hab
        exact (hneq a (Finset.mem_erase.mpr ⟨hav, ha⟩) hab.symm).elim
      · rw [Function.update_of_ne hav, Function.update_of_ne hbv] at hab
        exact hold.1 (Finset.mem_erase.mpr ⟨hav, ha⟩) (Finset.mem_erase.mpr ⟨hbv, hb⟩) hab
  · rw [himg]
    refine affineIndependent_insert_of_notMem_affineSpan hold.2 ?_
    rwa [Finset.coe_image]

theorem exists_affineSubspace_not_le_affineSpan_update {β : Finset ι} {v b : ι} (hvβ : v ∈ β)
    (hbβ : b ∈ β) (hbv : b ≠ v) (hβ : β.card ≤ 3) (φ : ι → E) (S : AffineSubspace ℝ E)
    (hS : Module.finrank ℝ S.direction = 1) (hb : φ b ∉ S) :
    ∃ B : AffineSubspace ℝ E, Module.finrank ℝ B.direction ≤ 2 ∧
      ∀ x, x ∉ B → ¬S ≤ affineSpan ℝ (Function.update φ v x '' ↑β) := by
  obtain ⟨s₀, hs₀⟩ : (S : Set E).Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty, AffineSubspace.coe_eq_bot_iff] at hne
    rw [hne, AffineSubspace.direction_bot, finrank_bot] at hS
    exact zero_ne_one hS
  refine ⟨affineSpan ℝ (insert (φ b) (S : Set E)), ?_, ?_⟩
  · rw [direction_affineSpan]
    have h := finrank_vectorSpan_insert_le S (φ b)
    omega
  · intro x hx hle
    apply hx
    have hbA : φ b ∈ affineSpan ℝ (Function.update φ v x '' ↑β) := by
      refine subset_affineSpan ℝ _ ⟨b, hbβ, ?_⟩
      exact Function.update_of_ne hbv x φ
    have hBle : affineSpan ℝ (insert (φ b) (S : Set E)) ≤
        affineSpan ℝ (Function.update φ v x '' ↑β) :=
      affineSpan_le.mpr (insert_subset hbA hle)
    have hBrank : 2 ≤ Module.finrank ℝ (affineSpan ℝ (insert (φ b) (S : Set E))).direction := by
      rw [AffineSubspace.direction_affineSpan_insert hs₀]
      have hlt : S.direction < Submodule.span ℝ {φ b -ᵥ s₀} ⊔ S.direction := by
        refine lt_of_le_of_ne le_sup_right fun heq => hb ?_
        have hmem : φ b -ᵥ s₀ ∈ S.direction := by
          rw [heq]
          exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
        have h := AffineSubspace.vadd_mem_of_mem_direction hmem hs₀
        rwa [vsub_vadd] at h
      have := Submodule.finrank_lt_finrank_of_lt hlt
      omega
    have hArank : Module.finrank ℝ (affineSpan ℝ (Function.update φ v x '' ↑β)).direction ≤ 2 := by
      have := finrank_direction_affineSpan_image_lt_card ⟨v, hvβ⟩ (Function.update φ v x)
      omega
    have heq := eq_of_le_of_finrank_direction_le hBle ⟨φ b, subset_affineSpan ℝ _ (mem_insert _ _)⟩
      (hArank.trans hBrank)
    rw [heq]
    exact subset_affineSpan ℝ _ ⟨v, hvβ, Function.update_self v x φ⟩

omit [FiniteDimensional ℝ E] in
theorem exists_affineSubspace_sum_smul_notMem_of_erase_eq_singleton {α β : Finset ι} {v b : ι}
    (hvβ : v ∈ β) (hβ : β.erase v = {b}) (hvα : v ∉ α) (φ : ι → E) (P : AffineSubspace ℝ E)
    (hPA : Module.finrank ℝ (P ⊓ affineSpan ℝ (φ '' ↑α)).direction ≤ 1) :
    ∃ B : AffineSubspace ℝ E, Module.finrank ℝ B.direction ≤ 2 ∧
      ∀ x, x ∉ B → ∀ w w' : ι → ℝ, ∑ u ∈ α, w u = 1 → (∀ u ∈ β, 0 < w' u) →
        ∑ u ∈ β, w' u = 1 →
        ∑ u ∈ α, w u • Function.update φ v x u = ∑ u ∈ β, w' u • Function.update φ v x u →
          ∑ u ∈ α, w u • Function.update φ v x u ∉ P := by
  have hbv : b ≠ v := by
    have hb : b ∈ β.erase v := by
      rw [hβ]
      exact Finset.mem_singleton_self b
    exact Finset.ne_of_mem_erase hb
  refine ⟨affineSpan ℝ (insert (φ b) ((P ⊓ affineSpan ℝ (φ '' ↑α) : AffineSubspace ℝ E) :
    Set E)), ?_, ?_⟩
  · rw [direction_affineSpan]
    have h := finrank_vectorSpan_insert_le (P ⊓ affineSpan ℝ (φ '' ↑α)) (φ b)
    omega
  · intro x hx w w' hw1 hw' hw'1 heq hzP
    apply hx
    have hαeq : ∑ u ∈ α, w u • Function.update φ v x u = ∑ u ∈ α, w u • φ u :=
      Finset.sum_congr rfl fun u hu => by
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hu hvα)]
    have hzm : ∑ u ∈ α, w u • Function.update φ v x u ∈ P ⊓ affineSpan ℝ (φ '' ↑α) := by
      refine (AffineSubspace.mem_inf_iff _ _ _).mpr ⟨hzP, ?_⟩
      rw [hαeq]
      exact sum_smul_mem_affineSpan_image hw1 φ
    have hmem := mem_affineSpan_insert_image_erase_of_sum_smul hvβ hw'1 (hw' v hvβ).ne'
      (Function.update φ v x)
    rw [← heq, Function.update_self, hβ, Finset.coe_singleton, image_singleton,
      Function.update_of_ne hbv] at hmem
    refine (affineSpan_le.mpr ?_) hmem
    rintro q (rfl | rfl)
    · exact subset_affineSpan ℝ _ (mem_insert_of_mem _ hzm)
    · exact subset_affineSpan ℝ _ (mem_insert _ _)

theorem not_inf_le_of_notMem_affineSpan_insert_inf {α β : Finset ι} {v a₁ a₂ : ι} (hvα : v ∈ α)
    (hα : α.erase v = {a₁, a₂}) (hvβ : v ∉ β) (hE : Module.finrank ℝ E = 3) (φ : ι → E)
    (P : AffineSubspace ℝ E) (ha : φ a₁ ≠ φ a₂) (ha₁P : φ a₁ ∉ P)
    (hβ2 : 2 ≤ Module.finrank ℝ (affineSpan ℝ (φ '' ↑β)).direction)
    (hβP : Module.finrank ℝ (affineSpan ℝ (φ '' ↑β) ⊓ P).direction ≤ 1) {x : E}
    (hx₁ : x ∉ line[ℝ, φ a₁, φ a₂])
    (hx₂ : x ∉ affineSpan ℝ (insert (φ a₁) ((affineSpan ℝ (φ '' ↑β) ⊓ P :
      AffineSubspace ℝ E) : Set E)))
    {w w' : ι → ℝ} (hw1 : ∑ u ∈ α, w u = 1) (hw'1 : ∑ u ∈ β, w' u = 1)
    (heq : ∑ u ∈ α, w u • Function.update φ v x u = ∑ u ∈ β, w' u • Function.update φ v x u) :
    ¬affineSpan ℝ (Function.update φ v x '' ↑α) ⊓
      affineSpan ℝ (Function.update φ v x '' ↑β) ≤ P := by
  intro hle
  have ha₁ : a₁ ∈ α.erase v := by
    rw [hα]
    exact Finset.mem_insert_self _ _
  have ha₂ : a₂ ∈ α.erase v := by
    rw [hα]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hβimg : Function.update φ v x '' ↑β = φ '' ↑β :=
    image_congr fun u hu => Function.update_of_ne (ne_of_mem_of_not_mem hu hvβ) x φ
  have hαimg : Function.update φ v x '' ↑α = insert x {φ a₁, φ a₂} := by
    rw [image_update_eq_insert_image_erase hvα, hα, Finset.coe_insert, Finset.coe_singleton,
      image_insert_eq, image_singleton]
  rw [hβimg, hαimg] at hle
  set Aα := affineSpan ℝ (insert x ({φ a₁, φ a₂} : Set E)) with hAα
  set Aβ := affineSpan ℝ (φ '' ↑β) with hAβ
  have hAα2 : 2 ≤ Module.finrank ℝ Aα.direction := by
    rw [hAα, ← affineSpan_insert_affineSpan, AffineSubspace.direction_affineSpan_insert
      (left_mem_affineSpan_pair ℝ (φ a₁) (φ a₂))]
    have hline : Module.finrank ℝ (line[ℝ, φ a₁, φ a₂]).direction = 1 := by
      rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.mpr ha)]
    have hlt : (line[ℝ, φ a₁, φ a₂]).direction <
        Submodule.span ℝ {x -ᵥ φ a₁} ⊔ (line[ℝ, φ a₁, φ a₂]).direction := by
      refine lt_of_le_of_ne le_sup_right fun h => hx₁ ?_
      have hmem : x -ᵥ φ a₁ ∈ (line[ℝ, φ a₁, φ a₂]).direction := by
        rw [h]
        exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
      have h' := AffineSubspace.vadd_mem_of_mem_direction hmem
        (left_mem_affineSpan_pair ℝ (φ a₁) (φ a₂))
      rwa [vsub_vadd] at h'
    have := Submodule.finrank_lt_finrank_of_lt hlt
    omega
  have hAαle : Module.finrank ℝ Aα.direction ≤ 2 := by
    rw [hAα, direction_affineSpan]
    have h1 := finrank_vectorSpan_insert_le_set ℝ ({φ a₁, φ a₂} : Set E) x
    rw [vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.mpr ha)] at h1
    omega
  have hzα : ∑ u ∈ α, w u • Function.update φ v x u ∈ Aα := by
    rw [hAα, ← hαimg]
    exact sum_smul_mem_affineSpan_image hw1 _
  have hzβ : ∑ u ∈ α, w u • Function.update φ v x u ∈ Aβ := by
    rw [heq, hAβ, ← hβimg]
    exact sum_smul_mem_affineSpan_image hw'1 _
  have hzL : ∑ u ∈ α, w u • Function.update φ v x u ∈ Aα ⊓ Aβ :=
    (AffineSubspace.mem_inf_iff _ _ _).mpr ⟨hzα, hzβ⟩
  have hLrank : 1 ≤ Module.finrank ℝ (Aα ⊓ Aβ).direction := by
    rw [AffineSubspace.direction_inf_of_mem_inf hzL]
    have h := Submodule.finrank_sup_add_finrank_inf_eq Aα.direction Aβ.direction
    have hsup := Submodule.finrank_le (Aα.direction ⊔ Aβ.direction)
    rw [hE] at hsup
    omega
  have hLm : Aα ⊓ Aβ ≤ Aβ ⊓ P := le_inf inf_le_right hle
  have hLeq : Aα ⊓ Aβ = Aβ ⊓ P :=
    eq_of_le_of_finrank_direction_le hLm ⟨_, hzL⟩ (hβP.trans hLrank)
  have hmle : Aβ ⊓ P ≤ Aα := by
    rw [← hLeq]
    exact inf_le_left
  have hBle : affineSpan ℝ (insert (φ a₁) ((Aβ ⊓ P : AffineSubspace ℝ E) : Set E)) ≤ Aα := by
    refine affineSpan_le.mpr (insert_subset ?_ hmle)
    rw [hAα]
    exact subset_affineSpan ℝ _ (mem_insert_of_mem _ (mem_insert _ _))
  have hmem : ∑ u ∈ α, w u • Function.update φ v x u ∈ Aβ ⊓ P := by
    rw [← hLeq]
    exact hzL
  have hBrank : 2 ≤ Module.finrank ℝ
      (affineSpan ℝ (insert (φ a₁) ((Aβ ⊓ P : AffineSubspace ℝ E) : Set E))).direction := by
    rw [AffineSubspace.direction_affineSpan_insert hmem]
    have hlt : (Aβ ⊓ P).direction <
        Submodule.span ℝ {φ a₁ -ᵥ ∑ u ∈ α, w u • Function.update φ v x u} ⊔
          (Aβ ⊓ P).direction := by
      refine lt_of_le_of_ne le_sup_right fun h => ha₁P ?_
      have hd : φ a₁ -ᵥ ∑ u ∈ α, w u • Function.update φ v x u ∈ (Aβ ⊓ P).direction := by
        rw [h]
        exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
      have h' := AffineSubspace.vadd_mem_of_mem_direction hd hmem
      rw [vsub_vadd] at h'
      exact ((AffineSubspace.mem_inf_iff _ _ _).mp h').2
    have h1 := Submodule.finrank_lt_finrank_of_lt hlt
    have h2 : 1 ≤ Module.finrank ℝ (Aβ ⊓ P).direction := by
      rw [← hLeq]
      exact hLrank
    omega
  have hfin := eq_of_le_of_finrank_direction_le hBle
    ⟨φ a₁, subset_affineSpan ℝ _ (mem_insert _ _)⟩ (hAαle.trans hBrank)
  apply hx₂
  rw [hfin, hAα]
  exact subset_affineSpan ℝ _ (mem_insert _ _)

end Steps

section Shared

variable {ι : Type*} [DecidableEq ι]

theorem exists_contDiff_sum_smul_notMem_of_shared_vertex {α β : Finset ι} {v a₁ a₂ b₁ b₂ : ι}
    (hvα : v ∈ α) (hvβ : v ∈ β) (hα : α.erase v = {a₁, a₂}) (hβ : β.erase v = {b₁, b₂})
    (φ : ι → EuclideanSpace ℝ (Fin 3)) (ha : φ a₁ ≠ φ a₂) (hb : φ b₁ ≠ φ b₂)
    (hb₁ : φ b₁ ∉ line[ℝ, φ a₁, φ a₂]) (S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))
    (hS : Module.finrank ℝ S.direction = 1) :
    ∃ f : ℝ × ℝ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ 1 f ∧
      ∀ x, x ∉ line[ℝ, φ a₁, φ a₂] → x ∉ line[ℝ, φ b₁, φ b₂] →
        x ∉ affineSpan ℝ {φ a₁, φ a₂, φ b₁} → x ∉ range f →
        ∀ w w' : ι → ℝ, (∀ u ∈ α, 0 < w u) → ∑ u ∈ α, w u = 1 → (∀ u ∈ β, 0 < w' u) →
          ∑ u ∈ β, w' u = 1 →
          ∑ u ∈ α, w u • Function.update φ v x u = ∑ u ∈ β, w' u • Function.update φ v x u →
            ∑ u ∈ α, w u • Function.update φ v x u ∉ S := by
  obtain ⟨p, hp⟩ : (S : Set (EuclideanSpace ℝ (Fin 3))).Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty, AffineSubspace.coe_eq_bot_iff] at hne
    rw [hne, AffineSubspace.direction_bot, finrank_bot] at hS
    exact zero_ne_one hS
  obtain ⟨d₀, -, hd₀⟩ := finrank_eq_one_iff'.mp hS
  obtain ⟨f, hf, hfx⟩ := exists_contDiff_of_mem_affineSpan_triple_inter p
    (d₀ : EuclideanSpace ℝ (Fin 3)) (φ a₁) (φ a₂) (φ b₁) (φ b₂) ha hb hb₁
  refine ⟨f, hf, fun x h₁ h₂ h₃ h₄ w w' hw hw1 hw' hw'1 heq hzS => ?_⟩
  obtain ⟨t, ht⟩ := hd₀ ⟨_ -ᵥ p, AffineSubspace.vsub_mem_direction hzS hp⟩
  have hz : ∑ u ∈ α, w u • Function.update φ v x u = p + t • (d₀ : EuclideanSpace ℝ (Fin 3)) := by
    have h := congrArg Subtype.val ht
    simp only [Submodule.coe_smul] at h
    rw [h, vsub_eq_sub]
    abel
  have himg : ∀ {γ : Finset ι} {c₁ c₂ : ι}, γ.erase v = {c₁, c₂} →
      Function.update φ v x '' ↑(γ.erase v) = {φ c₁, φ c₂} := by
    intro γ c₁ c₂ hγ
    have hc₁ : c₁ ∈ γ.erase v := by
      rw [hγ]
      exact Finset.mem_insert_self _ _
    have hc₂ : c₂ ∈ γ.erase v := by
      rw [hγ]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rw [hγ, Finset.coe_insert, Finset.coe_singleton, image_insert_eq, image_singleton,
      Function.update_of_ne (Finset.ne_of_mem_erase hc₁),
      Function.update_of_ne (Finset.ne_of_mem_erase hc₂)]
  have hxa := mem_affineSpan_insert_image_erase_of_sum_smul hvα hw1 (hw v hvα).ne'
    (Function.update φ v x)
  have hxb := mem_affineSpan_insert_image_erase_of_sum_smul hvβ hw'1 (hw' v hvβ).ne'
    (Function.update φ v x)
  rw [Function.update_self, himg hα, hz] at hxa
  rw [Function.update_self, himg hβ, ← heq, hz] at hxb
  rcases hfx t x hxa hxb with h | h | h | h
  · exact h₁ h
  · exact h₂ h
  · exact h₃ h
  · exact h₄ h

end Shared

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/GenericPlacementSteps.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/GenericPlacementClauses.lean ======
section


open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

section Helpers

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem finrank_direction_affineSpan_image_add_one_of_affineIndependent {s : Finset ι}
    {φ : ι → E} (hs : AffineIndependent ℝ (fun u : s => φ u)) (hne : s.Nonempty) :
    Module.finrank ℝ (affineSpan ℝ (φ '' ↑s)).direction + 1 = s.card := by
  obtain ⟨n, hn⟩ : ∃ n, s.card = n + 1 := ⟨s.card - 1, by have := hne.card_pos; omega⟩
  have h := hs.finrank_vectorSpan (n := n) (by rw [Fintype.card_coe]; exact hn)
  have hrange : Set.range (fun u : s => φ u) = φ '' ↑s := by
    ext y
    simp
  rw [hrange] at h
  rw [direction_affineSpan, h, hn]

theorem ne_of_affineIndependent_of_mem {s : Finset ι} {φ : ι → E}
    (hs : AffineIndependent ℝ (fun u : s => φ u)) {a b : ι} (ha : a ∈ s) (hb : b ∈ s)
    (hab : a ≠ b) : φ a ≠ φ b := fun h =>
  hab (congrArg Subtype.val (hs.injective
    (show (fun u : s => φ u) ⟨a, ha⟩ = (fun u : s => φ u) ⟨b, hb⟩ from h)))

theorem notMem_affineSpan_pair_of_affineIndependent {s : Finset ι} {φ : ι → E}
    (hs : AffineIndependent ℝ (fun u : s => φ u)) {a₁ a₂ b : ι} (h₁ : a₁ ∈ s) (h₂ : a₂ ∈ s)
    (hb : b ∈ s) (hb₁ : b ≠ a₁) (hb₂ : b ≠ a₂) : φ b ∉ line[ℝ, φ a₁, φ a₂] := by
  have h := hs.notMem_affineSpan_sdiff ⟨b, hb⟩ {⟨a₁, h₁⟩, ⟨a₂, h₂⟩}
  have hdiff : ({⟨a₁, h₁⟩, ⟨a₂, h₂⟩} : Set s) \ {⟨b, hb⟩} = {⟨a₁, h₁⟩, ⟨a₂, h₂⟩} := by
    apply sdiff_singleton_eq_self
    rintro (h | h)
    · exact hb₁ (congrArg Subtype.val h)
    · exact hb₂ (congrArg Subtype.val h)
  rw [hdiff, image_insert_eq, image_singleton] at h
  exact h

theorem finrank_vectorSpan_pair_le_one (p q : E) :
    Module.finrank ℝ (vectorSpan ℝ ({p, q} : Set E)) ≤ 1 := by
  rw [vectorSpan_pair]
  by_cases h : p -ᵥ q = 0
  · rw [h, Submodule.span_singleton_eq_bot.mpr rfl, finrank_bot]
    omega
  · rw [finrank_span_singleton h]

theorem finrank_vectorSpan_triple_le_two (p q r : E) :
    Module.finrank ℝ (vectorSpan ℝ ({p, q, r} : Set E)) ≤ 2 := by
  have h := finrank_vectorSpan_insert_le_set ℝ ({q, r} : Set E) p
  have h' := finrank_vectorSpan_pair_le_one q r
  omega

theorem dimH_coe_le_finrank_direction [FiniteDimensional ℝ E] (A : AffineSubspace ℝ E) :
    dimH (A : Set E) ≤ Module.finrank ℝ A.direction := by
  rcases (A : Set E).eq_empty_or_nonempty with hA | hA
  · rw [hA, dimH_empty]
    exact zero_le
  · rw [Real.Convex.dimH_eq_finrank_vectorSpan A.convex hA,
      ← AffineSubspace.direction_eq_vectorSpan]

theorem dimH_lt_three_of_finrank_direction_le_two
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))) (h : Module.finrank ℝ A.direction ≤ 2) :
    dimH (A : Set (EuclideanSpace ℝ (Fin 3))) < 3 := by
  calc dimH (A : Set (EuclideanSpace ℝ (Fin 3))) ≤ Module.finrank ℝ A.direction :=
        dimH_coe_le_finrank_direction A
    _ ≤ ((2 : ℕ) : ENNReal) := by exact_mod_cast h
    _ < 3 := by norm_num

theorem dimH_lt_two_of_finrank_direction_le_one
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))) (h : Module.finrank ℝ A.direction ≤ 1) :
    dimH (A : Set (EuclideanSpace ℝ (Fin 3))) < 2 := by
  calc dimH (A : Set (EuclideanSpace ℝ (Fin 3))) ≤ Module.finrank ℝ A.direction :=
        dimH_coe_le_finrank_direction A
    _ ≤ ((1 : ℕ) : ENNReal) := by exact_mod_cast h
    _ < 2 := by norm_num

theorem dimH_range_lt_three {f : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hf : ContDiff ℝ 1 f) :
    dimH (range f) < 3 := by
  have h := (hf.differentiable one_ne_zero).dimH_range_le
  rw [Module.finrank_prod, Module.finrank_self] at h
  calc dimH (range f) ≤ ((1 + 1 : ℕ) : ENNReal) := h
    _ < 3 := by norm_num

theorem guard_update_of_forall_notMem_affineSpan [DecidableEq ι] {U Vf Bv T : Finset ι}
    {Afz : Set ι} [DecidablePred (· ∈ Afz)] (hVf : ∀ u, u ∈ Vf ↔ u ∈ U ∧ u ∉ Afz) {v : ι}
    (hvV : v ∈ Vf) {φ : ι → E}
    (hguard : ∀ s ⊆ U, (∀ u ∈ s, u ∈ Vf → u ∈ T) → s.card ≤ 4 → (s ∩ Bv).card ≤ 3 →
      AffineIndependent ℝ (fun u : s.filter (· ∈ Afz) => φ u) →
        AffineIndependent ℝ (fun u : s => φ u))
    {x : E} (hx : ∀ s ⊆ U, v ∈ s → (∀ u ∈ s, u ∈ Vf → u ∈ insert v T) → s.card ≤ 4 →
      (s ∩ Bv).card ≤ 3 → x ∉ affineSpan ℝ (φ '' ↑(s.erase v))) :
    ∀ s ⊆ U, (∀ u ∈ s, u ∈ Vf → u ∈ insert v T) → s.card ≤ 4 → (s ∩ Bv).card ≤ 3 →
      AffineIndependent ℝ (fun u : s.filter (· ∈ Afz) => Function.update φ v x u) →
        AffineIndependent ℝ (fun u : s => Function.update φ v x u) := by
  intro s hsU hfree h4 h3 hfrz
  have hvA : v ∉ Afz := ((hVf v).mp hvV).2
  have hfrz' : AffineIndependent ℝ (fun u : s.filter (· ∈ Afz) => φ u) := by
    have heq : (fun u : s.filter (· ∈ Afz) => Function.update φ v x u) =
        fun u : s.filter (· ∈ Afz) => φ u :=
      funext fun u => Function.update_of_ne
        (fun h : (u : ι) = v => hvA (h ▸ (Finset.mem_filter.mp u.2).2)) x φ
    rwa [heq] at hfrz
  by_cases hvs : v ∈ s
  · have hs' : AffineIndependent ℝ (fun u : s.erase v => φ u) := by
      refine hguard (s.erase v) ((Finset.erase_subset v s).trans hsU) (fun u hu huV => ?_)
        (Finset.card_erase_le.trans h4) ((Finset.card_le_card fun u hu =>
          Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase (Finset.mem_inter.mp hu).1,
            (Finset.mem_inter.mp hu).2⟩).trans h3) ?_
      · exact (Finset.mem_insert.mp (hfree u (Finset.mem_of_mem_erase hu) huV)).resolve_left
          (Finset.ne_of_mem_erase hu)
      · have hf : (s.erase v).filter (· ∈ Afz) = s.filter (· ∈ Afz) := by
          rw [Finset.filter_erase, Finset.erase_eq_of_notMem]
          intro h
          exact hvA (Finset.mem_filter.mp h).2
        rw [hf]
        exact hfrz'
    exact affineIndependent_update_of_notMem_affineSpan_erase hvs hs' (hx s hsU hvs hfree h4 h3)
  · have hs : AffineIndependent ℝ (fun u : s => φ u) :=
      hguard s hsU (fun u hu huV => (Finset.mem_insert.mp (hfree u hu huV)).resolve_left
        fun h => hvs (h ▸ hu)) h4 h3 hfrz'
    have heq : (fun u : s => Function.update φ v x u) = fun u : s => φ u :=
      funext fun u => Function.update_of_ne (fun h : (u : ι) = v => hvs (h ▸ u.2)) x φ
    rw [heq]
    exact hs

end Helpers

section Clauses

variable {ι : Type*} [DecidableEq ι]

theorem exists_dimH_lt_tri_update {ιS : Type*} [Finite ιS] {Bv T : Finset ι} {v : ι}
    (φ : ι → EuclideanSpace ℝ (Fin 3)) (S : ιS → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))
    (hS : ∀ j, Module.finrank ℝ (S j).direction = 1) (hline : ∀ u ∈ T, ∀ j, φ u ∉ S j)
    (htri : ∀ β ⊆ T, β.card = 3 → ¬β ⊆ Bv → ∀ j, ¬S j ≤ affineSpan ℝ (φ '' ↑β)) :
    ∃ B : Set (EuclideanSpace ℝ (Fin 3)), dimH B < 3 ∧ ∀ x, x ∉ B →
      ∀ β ⊆ insert v T, β.card = 3 → ¬β ⊆ Bv → ∀ j,
        ¬S j ≤ affineSpan ℝ (Function.update φ v x '' ↑β) := by
  have hK : {k : Finset ι × ιS | k.1 ⊆ insert v T}.Finite :=
    ((insert v T).powerset.finite_toSet.prod finite_univ).subset
      fun k hk => ⟨Finset.mem_powerset.mpr hk, mem_univ _⟩
  refine (exists_dimH_inter_lt_forall_of_finite hK univ (c := 3) (by norm_num)
    (fun k x => k.1.card = 3 → ¬k.1 ⊆ Bv →
      ¬S k.2 ≤ affineSpan ℝ (Function.update φ v x '' ↑k.1)) ?_).elim fun B hBB =>
    ⟨B, by simpa using hBB.1, fun x hx β hβ h3 hβB j =>
      hBB.2 x (mem_univ x) hx (β, j) hβ h3 hβB⟩
  rintro ⟨β, j⟩ hβ
  change β ⊆ insert v T at hβ
  by_cases hvβ : v ∈ β
  · by_cases h3 : β.card = 3
    · obtain ⟨b, hb⟩ : (β.erase v).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hvβ, h3]
        norm_num
      have hbT : b ∈ T := (Finset.mem_insert.mp (hβ (Finset.mem_of_mem_erase hb))).resolve_left
        (Finset.ne_of_mem_erase hb)
      obtain ⟨A, hA, hAx⟩ := exists_affineSubspace_not_le_affineSpan_update hvβ
        (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb) h3.le φ (S j) (hS j)
        (hline b hbT j)
      exact ⟨A, by rw [inter_univ]; exact dimH_lt_three_of_finrank_direction_le_two A hA,
        fun x _ hx _ _ => hAx x hx⟩
    · exact ⟨∅, by simp, fun x _ _ h => absurd h h3⟩
  · refine ⟨∅, by simp, fun x _ _ h3 hβB => ?_⟩
    have himg : Function.update φ v x '' ↑β = φ '' ↑β :=
      image_congr fun u hu => Function.update_of_ne (fun h : u = v => hvβ (h ▸ hu)) x φ
    rw [himg]
    exact htri β (fun u hu => (Finset.mem_insert.mp (hβ hu)).resolve_left
      fun h => hvβ (h ▸ hu)) h3 hβB j

theorem exists_dimH_lt_skeleton_update {ιS : Type*} [Finite ιS] {Bv T : Finset ι} {v : ι}
    (hvB : v ∉ Bv) (φ : ι → EuclideanSpace ℝ (Fin 3))
    (S : ιS → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))
    (hS : ∀ j, Module.finrank ℝ (S j).direction = 1)
    (hind : ∀ s ⊆ T, s.card ≤ 3 → AffineIndependent ℝ (fun u : s => φ u))
    (hline : ∀ u ∈ T, ∀ j, φ u ∉ S j)
    (htri : ∀ β ⊆ T, β.card = 3 → ¬β ⊆ Bv → ∀ j, ¬S j ≤ affineSpan ℝ (φ '' ↑β))
    (hskel : ∀ α ⊆ T, ∀ β ⊆ T,
      ((α.card = 3 ∧ β.card = 3 ∧ ¬α ⊆ Bv ∧ ¬β ⊆ Bv ∧ (α ∩ β).card ≤ 1) ∨
        (α.card = 3 ∧ ¬α ⊆ Bv ∧ β.card = 2 ∧ Disjoint α β) ∨
        (α.card = 2 ∧ β.card = 2 ∧ α ⊆ Bv ∧ β ⊆ Bv ∧ Disjoint α β)) →
      ∀ j (w w' : ι → ℝ), (∀ u ∈ α, 0 < w u) → ∑ u ∈ α, w u = 1 → (∀ u ∈ β, 0 < w' u) →
        ∑ u ∈ β, w' u = 1 → ∑ u ∈ α, w u • φ u = ∑ u ∈ β, w' u • φ u →
          ∑ u ∈ α, w u • φ u ∉ S j) :
    ∃ B : Set (EuclideanSpace ℝ (Fin 3)), dimH B < 3 ∧ ∀ x, x ∉ B →
      ∀ α ⊆ insert v T, ∀ β ⊆ insert v T,
        ((α.card = 3 ∧ β.card = 3 ∧ ¬α ⊆ Bv ∧ ¬β ⊆ Bv ∧ (α ∩ β).card ≤ 1) ∨
          (α.card = 3 ∧ ¬α ⊆ Bv ∧ β.card = 2 ∧ Disjoint α β) ∨
          (α.card = 2 ∧ β.card = 2 ∧ α ⊆ Bv ∧ β ⊆ Bv ∧ Disjoint α β)) →
        ∀ j (w w' : ι → ℝ), (∀ u ∈ α, 0 < w u) → ∑ u ∈ α, w u = 1 → (∀ u ∈ β, 0 < w' u) →
          ∑ u ∈ β, w' u = 1 →
          ∑ u ∈ α, w u • Function.update φ v x u = ∑ u ∈ β, w' u • Function.update φ v x u →
            ∑ u ∈ α, w u • Function.update φ v x u ∉ S j := by
  have hsubT : ∀ γ ⊆ insert v T, v ∉ γ → γ ⊆ T := fun γ hγ hv u hu =>
    (Finset.mem_insert.mp (hγ hu)).resolve_left fun h => hv (h ▸ hu)
  have hsumeq : ∀ (γ : Finset ι), v ∉ γ → ∀ (w : ι → ℝ) (x : EuclideanSpace ℝ (Fin 3)),
      ∑ u ∈ γ, w u • Function.update φ v x u = ∑ u ∈ γ, w u • φ u := fun γ hv w x =>
    Finset.sum_congr rfl fun u hu => by rw [Function.update_of_ne (fun h : u = v => hv (h ▸ hu))]
  have hsub3 : ∀ γ ⊆ T, γ.card = 3 → ¬γ ⊆ Bv → ∀ j,
      ((S j : Set (EuclideanSpace ℝ (Fin 3))) ∩ affineSpan ℝ (φ '' ↑γ)).Subsingleton :=
    fun γ hγ h3 hB j => inter_subsingleton_of_not_le (hS j).le (htri γ hγ h3 hB j)
  have hsub2 : ∀ γ ⊆ T, γ.card = 2 → ∀ j,
      ((S j : Set (EuclideanSpace ℝ (Fin 3))) ∩ affineSpan ℝ (φ '' ↑γ)).Subsingleton := by
    intro γ hγ h2 j
    obtain ⟨b, hb⟩ : γ.Nonempty := by
      rw [← Finset.card_pos, h2]
      norm_num
    have hrank : Module.finrank ℝ (affineSpan ℝ (φ '' ↑γ)).direction ≤ 1 := by
      have := finrank_direction_affineSpan_image_lt_card ⟨b, hb⟩ φ
      omega
    have hnle : ¬affineSpan ℝ (φ '' ↑γ) ≤ S j := fun hle =>
      hline b (hγ hb) j (hle (subset_affineSpan ℝ _ (mem_image_of_mem φ hb)))
    rw [inter_comm]
    exact inter_subsingleton_of_not_le hrank hnle
  have hK : {k : Finset ι × Finset ι × ιS | k.1 ⊆ insert v T ∧ k.2.1 ⊆ insert v T}.Finite :=
    ((insert v T).powerset.finite_toSet.prod
      ((insert v T).powerset.finite_toSet.prod finite_univ)).subset
      fun k hk => ⟨Finset.mem_powerset.mpr hk.1, Finset.mem_powerset.mpr hk.2, mem_univ _⟩
  refine (exists_dimH_inter_lt_forall_of_finite hK univ (c := 3) (by norm_num)
    (fun k x => ((k.1.card = 3 ∧ k.2.1.card = 3 ∧ ¬k.1 ⊆ Bv ∧ ¬k.2.1 ⊆ Bv ∧
        (k.1 ∩ k.2.1).card ≤ 1) ∨
        (k.1.card = 3 ∧ ¬k.1 ⊆ Bv ∧ k.2.1.card = 2 ∧ Disjoint k.1 k.2.1) ∨
        (k.1.card = 2 ∧ k.2.1.card = 2 ∧ k.1 ⊆ Bv ∧ k.2.1 ⊆ Bv ∧ Disjoint k.1 k.2.1)) →
      ∀ (w w' : ι → ℝ), (∀ u ∈ k.1, 0 < w u) → ∑ u ∈ k.1, w u = 1 →
        (∀ u ∈ k.2.1, 0 < w' u) → ∑ u ∈ k.2.1, w' u = 1 →
        ∑ u ∈ k.1, w u • Function.update φ v x u =
          ∑ u ∈ k.2.1, w' u • Function.update φ v x u →
          ∑ u ∈ k.1, w u • Function.update φ v x u ∉ S k.2.2) ?_).elim fun B hBB =>
    ⟨B, by simpa using hBB.1, fun x hx α hα β hβ hk j w w' =>
      hBB.2 x (mem_univ x) hx (α, β, j) ⟨hα, hβ⟩ hk w w'⟩
  rintro ⟨α, β, j⟩ ⟨hα, hβ⟩
  change α ⊆ insert v T at hα
  change β ⊆ insert v T at hβ
  dsimp only
  by_cases hvα : v ∈ α <;> by_cases hvβ : v ∈ β
  · by_cases hTT : α.card = 3 ∧ β.card = 3 ∧ ¬α ⊆ Bv ∧ ¬β ⊆ Bv ∧ (α ∩ β).card ≤ 1
    · obtain ⟨h3α, h3β, -, -, hint⟩ := hTT
      have hαβ : ∀ u ∈ α, u ∈ β → u = v := fun u hu hu' =>
        Finset.card_le_one.mp hint u (Finset.mem_inter.mpr ⟨hu, hu'⟩) v
          (Finset.mem_inter.mpr ⟨hvα, hvβ⟩)
      obtain ⟨a₁, a₂, ha₁₂, hαe⟩ := Finset.card_eq_two.mp
        (by rw [Finset.card_erase_of_mem hvα, h3α] : (α.erase v).card = 2)
      obtain ⟨b₁, b₂, hb₁₂, hβe⟩ := Finset.card_eq_two.mp
        (by rw [Finset.card_erase_of_mem hvβ, h3β] : (β.erase v).card = 2)
      have ha₁ : a₁ ∈ α.erase v := by
        rw [hαe]
        exact Finset.mem_insert_self _ _
      have ha₂ : a₂ ∈ α.erase v := by
        rw [hαe]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hb₁ : b₁ ∈ β.erase v := by
        rw [hβe]
        exact Finset.mem_insert_self _ _
      have hb₂ : b₂ ∈ β.erase v := by
        rw [hβe]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hT : ∀ {γ : Finset ι} {u : ι}, γ ⊆ insert v T → u ∈ γ.erase v → u ∈ T :=
        fun hγ hu => (Finset.mem_insert.mp (hγ (Finset.mem_of_mem_erase hu))).resolve_left
          (Finset.ne_of_mem_erase hu)
      have hb₁α : b₁ ∉ α := fun h =>
        Finset.ne_of_mem_erase hb₁ (hαβ b₁ h (Finset.mem_of_mem_erase hb₁))
      have hb₁a₁ : b₁ ≠ a₁ := fun h => hb₁α (h ▸ Finset.mem_of_mem_erase ha₁)
      have hb₁a₂ : b₁ ≠ a₂ := fun h => hb₁α (h ▸ Finset.mem_of_mem_erase ha₂)
      have hA3 := hind {a₁, a₂, b₁} (by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact hT hα ha₁
        · exact hT hα ha₂
        · exact hT hβ hb₁) Finset.card_le_three
      have hB2 := hind {b₁, b₂} (by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact hT hβ hb₁
        · exact hT hβ hb₂) (Finset.card_le_two.trans (by norm_num))
      have hne_a : φ a₁ ≠ φ a₂ := ne_of_affineIndependent_of_mem hA3 (by simp) (by simp) ha₁₂
      have hne_b : φ b₁ ≠ φ b₂ := ne_of_affineIndependent_of_mem hB2 (by simp) (by simp) hb₁₂
      have hline₁ : φ b₁ ∉ line[ℝ, φ a₁, φ a₂] :=
        notMem_affineSpan_pair_of_affineIndependent hA3 (by simp) (by simp) (by simp) hb₁a₁ hb₁a₂
      obtain ⟨f, hf, hfx⟩ := exists_contDiff_sum_smul_notMem_of_shared_vertex hvα hvβ hαe hβe φ
        hne_a hne_b hline₁ (S j) (hS j)
      refine ⟨(line[ℝ, φ a₁, φ a₂] : Set (EuclideanSpace ℝ (Fin 3))) ∪ line[ℝ, φ b₁, φ b₂] ∪
        affineSpan ℝ {φ a₁, φ a₂, φ b₁} ∪ range f, ?_, ?_⟩
      · rw [inter_univ, dimH_union, dimH_union, dimH_union]
        refine max_lt (max_lt (max_lt ?_ ?_) ?_) (dimH_range_lt_three hf)
        · refine dimH_lt_three_of_finrank_direction_le_two _ ?_
          rw [direction_affineSpan]
          exact (finrank_vectorSpan_pair_le_one _ _).trans (by norm_num)
        · refine dimH_lt_three_of_finrank_direction_le_two _ ?_
          rw [direction_affineSpan]
          exact (finrank_vectorSpan_pair_le_one _ _).trans (by norm_num)
        · refine dimH_lt_three_of_finrank_direction_le_two _ ?_
          rw [direction_affineSpan]
          exact finrank_vectorSpan_triple_le_two _ _ _
      · intro x _ hx _ w w' hw hw1 hw' hw'1 heq
        exact hfx x (fun h => hx (Or.inl (Or.inl (Or.inl h))))
          (fun h => hx (Or.inl (Or.inl (Or.inr h)))) (fun h => hx (Or.inl (Or.inr h)))
          (fun h => hx (Or.inr h)) w w' hw hw1 hw' hw'1 heq
    · refine ⟨∅, by simp, fun x _ _ hk => ?_⟩
      rcases hk with h | ⟨_, _, _, hdisj⟩ | ⟨_, _, _, _, hdisj⟩
      · exact absurd h hTT
      · exact absurd hvβ (Finset.disjoint_left.mp hdisj hvα)
      · exact absurd hvβ (Finset.disjoint_left.mp hdisj hvα)
  · have hβT := hsubT β hβ hvβ
    by_cases hk : (α.card = 3 ∧ β.card = 3 ∧ ¬α ⊆ Bv ∧ ¬β ⊆ Bv ∧ (α ∩ β).card ≤ 1) ∨
        (α.card = 3 ∧ ¬α ⊆ Bv ∧ β.card = 2 ∧ Disjoint α β)
    · have hsubs : ((S j : Set (EuclideanSpace ℝ (Fin 3))) ∩
          affineSpan ℝ (φ '' ↑β)).Subsingleton := by
        rcases hk with ⟨_, h3β, _, hβB, _⟩ | ⟨_, _, h2β, _⟩
        · exact hsub3 β hβT h3β hβB j
        · exact hsub2 β hβT h2β j
      obtain ⟨A, hA, hAx⟩ :=
        exists_affineSubspace_sum_smul_notMem_of_inter_subsingleton hvα hvβ φ (S j) hsubs
      have hα3 : α.card ≤ 3 := by
        rcases hk with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      exact ⟨A, by rw [inter_univ]; exact dimH_lt_three_of_finrank_direction_le_two A (by omega),
        fun x _ hx _ w w' hw hw1 _ hw'1 heq => hAx x hx w w' hw hw1 hw'1 heq⟩
    · refine ⟨∅, by simp, fun x _ _ hk' => ?_⟩
      rcases hk' with h | h | ⟨_, _, hαB, _, _⟩
      · exact absurd (Or.inl h) hk
      · exact absurd (Or.inr h) hk
      · exact absurd (hαB hvα) hvB
  · have hαT := hsubT α hα hvα
    by_cases hk : (α.card = 3 ∧ β.card = 3 ∧ ¬α ⊆ Bv ∧ ¬β ⊆ Bv ∧ (α ∩ β).card ≤ 1) ∨
        (α.card = 3 ∧ ¬α ⊆ Bv ∧ β.card = 2 ∧ Disjoint α β)
    · have hsubs : ((S j : Set (EuclideanSpace ℝ (Fin 3))) ∩
          affineSpan ℝ (φ '' ↑α)).Subsingleton := by
        rcases hk with ⟨h3α, _, hαB, _, _⟩ | ⟨h3α, hαB, _, _⟩
        · exact hsub3 α hαT h3α hαB j
        · exact hsub3 α hαT h3α hαB j
      obtain ⟨A, hA, hAx⟩ :=
        exists_affineSubspace_sum_smul_notMem_of_inter_subsingleton hvβ hvα φ (S j) hsubs
      have hβ3 : β.card ≤ 3 := by
        rcases hk with ⟨_, h, _⟩ | ⟨_, _, h, _⟩ <;> omega
      refine ⟨A, by rw [inter_univ]; exact dimH_lt_three_of_finrank_direction_le_two A (by omega),
        fun x _ hx _ w w' _ hw1 hw' hw'1 heq => ?_⟩
      rw [heq]
      exact hAx x hx w' w hw' hw'1 hw1 heq.symm
    · refine ⟨∅, by simp, fun x _ _ hk' => ?_⟩
      rcases hk' with h | h | ⟨_, _, _, hβB, _⟩
      · exact absurd (Or.inl h) hk
      · exact absurd (Or.inr h) hk
      · exact absurd (hβB hvβ) hvB
  · refine ⟨∅, by simp, fun x _ _ hk w w' hw hw1 hw' hw'1 heq => ?_⟩
    rw [hsumeq α hvα w x] at heq ⊢
    rw [hsumeq β hvβ w' x] at heq
    exact hskel α (hsubT α hα hvα) β (hsubT β hβ hvβ) hk j w w' hw hw1 hw' hw'1 heq

theorem exists_dimH_lt_fold_update {ιP : Type*} [Finite ιP] {Bv T : Finset ι} {v : ι}
    (φ : ι → EuclideanSpace ℝ (Fin 3)) (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)
    (P : ιP → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))
    (hind : ∀ s ⊆ T, s.card ≤ 3 → AffineIndependent ℝ (fun u : s => φ u))
    (hplane : ∀ u ∈ T, ∀ j, (u ∈ Bv → ¬(LinearMap.ker ℓ).toAffineSubspace ≤ P j) → φ u ∉ P j)
    (hfold : ∀ α ⊆ T, ∀ β ⊆ T, α.card = 3 → ¬α ⊆ Bv → β.card = 2 → ¬β ⊆ Bv →
      Disjoint α β → ∀ j, ¬(LinearMap.ker ℓ).toAffineSubspace ≤ P j →
        ∀ w w' : ι → ℝ, (∀ u ∈ α, 0 < w u) → ∑ u ∈ α, w u = 1 → (∀ u ∈ β, 0 < w' u) →
          ∑ u ∈ β, w' u = 1 → ∑ u ∈ α, w u • φ u = ∑ u ∈ β, w' u • φ u →
            ∑ u ∈ α, w u • φ u ∉ P j) :
    ∃ B : Set (EuclideanSpace ℝ (Fin 3)), dimH B < 3 ∧ ∀ x, x ∉ B →
      ∀ α ⊆ insert v T, ∀ β ⊆ insert v T, α.card = 3 → ¬α ⊆ Bv → β.card = 2 → ¬β ⊆ Bv →
        Disjoint α β → ∀ j, ¬(LinearMap.ker ℓ).toAffineSubspace ≤ P j →
          ∀ w w' : ι → ℝ, (∀ u ∈ α, 0 < w u) → ∑ u ∈ α, w u = 1 → (∀ u ∈ β, 0 < w' u) →
            ∑ u ∈ β, w' u = 1 →
            ∑ u ∈ α, w u • Function.update φ v x u =
              ∑ u ∈ β, w' u • Function.update φ v x u →
              ∑ u ∈ α, w u • Function.update φ v x u ∉ P j := by
  have hsubT : ∀ γ ⊆ insert v T, v ∉ γ → γ ⊆ T := fun γ hγ hv u hu =>
    (Finset.mem_insert.mp (hγ hu)).resolve_left fun h => hv (h ▸ hu)
  have hsumeq : ∀ (γ : Finset ι), v ∉ γ → ∀ (w : ι → ℝ) (x : EuclideanSpace ℝ (Fin 3)),
      ∑ u ∈ γ, w u • Function.update φ v x u = ∑ u ∈ γ, w u • φ u := fun γ hv w x =>
    Finset.sum_congr rfl fun u hu => by rw [Function.update_of_ne (fun h : u = v => hv (h ▸ hu))]
  have hK : {k : Finset ι × Finset ι × ιP | k.1 ⊆ insert v T ∧ k.2.1 ⊆ insert v T}.Finite :=
    ((insert v T).powerset.finite_toSet.prod
      ((insert v T).powerset.finite_toSet.prod finite_univ)).subset
      fun k hk => ⟨Finset.mem_powerset.mpr hk.1, Finset.mem_powerset.mpr hk.2, mem_univ _⟩
  refine (exists_dimH_inter_lt_forall_of_finite hK univ (c := 3) (by norm_num)
    (fun k x => k.1.card = 3 → ¬k.1 ⊆ Bv → k.2.1.card = 2 → ¬k.2.1 ⊆ Bv →
      Disjoint k.1 k.2.1 → ¬(LinearMap.ker ℓ).toAffineSubspace ≤ P k.2.2 →
        ∀ w w' : ι → ℝ, (∀ u ∈ k.1, 0 < w u) → ∑ u ∈ k.1, w u = 1 →
          (∀ u ∈ k.2.1, 0 < w' u) → ∑ u ∈ k.2.1, w' u = 1 →
          ∑ u ∈ k.1, w u • Function.update φ v x u =
            ∑ u ∈ k.2.1, w' u • Function.update φ v x u →
            ∑ u ∈ k.1, w u • Function.update φ v x u ∉ P k.2.2) ?_).elim fun B hBB =>
    ⟨B, by simpa using hBB.1, fun x hx α hα β hβ h3 hαB h2 hβB hd j =>
      hBB.2 x (mem_univ x) hx (α, β, j) ⟨hα, hβ⟩ h3 hαB h2 hβB hd⟩
  rintro ⟨α, β, j⟩ ⟨hα, hβ⟩
  change α ⊆ insert v T at hα
  change β ⊆ insert v T at hβ
  dsimp only
  by_cases hvα : v ∈ α <;> by_cases hvβ : v ∈ β
  · exact ⟨∅, by simp, fun x _ _ _ _ _ _ hd => absurd hvβ (Finset.disjoint_left.mp hd hvα)⟩
  · have hβT := hsubT β hβ hvβ
    by_cases hk : α.card = 3 ∧ β.card = 2 ∧ ¬β ⊆ Bv
    · obtain ⟨h3α, h2β, hβB⟩ := hk
      obtain ⟨b, hbβ, hbB⟩ := Finset.not_subset.mp hβB
      have hbP : φ b ∉ P j := hplane b (hβT hbβ) j fun h => absurd h hbB
      have hrank : Module.finrank ℝ (affineSpan ℝ (φ '' ↑β)).direction ≤ 1 := by
        have := finrank_direction_affineSpan_image_lt_card ⟨b, hbβ⟩ φ
        omega
      have hnle : ¬affineSpan ℝ (φ '' ↑β) ≤ P j := fun hle =>
        hbP (hle (subset_affineSpan ℝ _ (mem_image_of_mem φ hbβ)))
      have hsubs : ((P j : Set (EuclideanSpace ℝ (Fin 3))) ∩
          affineSpan ℝ (φ '' ↑β)).Subsingleton := by
        rw [inter_comm]
        exact inter_subsingleton_of_not_le hrank hnle
      obtain ⟨A, hA, hAx⟩ :=
        exists_affineSubspace_sum_smul_notMem_of_inter_subsingleton hvα hvβ φ (P j) hsubs
      exact ⟨A, by rw [inter_univ]; exact dimH_lt_three_of_finrank_direction_le_two A (by omega),
        fun x _ hx _ _ _ _ _ _ w w' hw hw1 _ hw'1 heq => hAx x hx w w' hw hw1 hw'1 heq⟩
    · exact ⟨∅, by simp, fun x _ _ h3 _ h2 hβB => absurd ⟨h3, h2, hβB⟩ hk⟩
  · have hαT := hsubT α hα hvα
    by_cases hk : α.card = 3 ∧ ¬α ⊆ Bv ∧ β.card = 2
    · obtain ⟨h3α, hαB, h2β⟩ := hk
      obtain ⟨b, hβe⟩ := Finset.card_eq_one.mp
        (by rw [Finset.card_erase_of_mem hvβ, h2β] : (β.erase v).card = 1)
      obtain ⟨a, haα, haB⟩ := Finset.not_subset.mp hαB
      have haP : φ a ∉ P j := hplane a (hαT haα) j fun h => absurd h haB
      have hαind := hind α hαT h3α.le
      have hαrank := finrank_direction_affineSpan_image_add_one_of_affineIndependent hαind
        ⟨a, haα⟩
      have hnle : ¬affineSpan ℝ (φ '' ↑α) ≤ P j := fun hle =>
        haP (hle (subset_affineSpan ℝ _ (mem_image_of_mem φ haα)))
      have hPA : Module.finrank ℝ (P j ⊓ affineSpan ℝ (φ '' ↑α)).direction ≤ 1 := by
        have := finrank_direction_inf_lt_of_not_le (by omega) hnle
        omega
      obtain ⟨A, hA, hAx⟩ :=
        exists_affineSubspace_sum_smul_notMem_of_erase_eq_singleton hvβ hβe hvα φ (P j) hPA
      exact ⟨A, by rw [inter_univ]; exact dimH_lt_three_of_finrank_direction_le_two A hA,
        fun x _ hx _ _ _ _ _ _ w w' _ hw1 hw' hw'1 heq => hAx x hx w w' hw1 hw' hw'1 heq⟩
    · exact ⟨∅, by simp, fun x _ _ h3 hαB h2 => absurd ⟨h3, hαB, h2⟩ hk⟩
  · refine ⟨∅, by simp, fun x _ _ h3 hαB h2 hβB hd hker w w' hw hw1 hw' hw'1 heq => ?_⟩
    rw [hsumeq α hvα w x] at heq ⊢
    rw [hsumeq β hvβ w' x] at heq
    exact hfold α (hsubT α hα hvα) β (hsubT β hβ hvβ) h3 hαB h2 hβB hd j hker w w' hw hw1 hw'
      hw'1 heq

theorem exists_dimH_lt_cross_update {ιP : Type*} [Finite ιP] {Bv T : Finset ι} {v : ι}
    (φ : ι → EuclideanSpace ℝ (Fin 3)) (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)
    (P : ιP → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))
    (hind : ∀ s ⊆ T, s.card ≤ 3 → AffineIndependent ℝ (fun u : s => φ u))
    (hplane : ∀ u ∈ T, ∀ j, (u ∈ Bv → ¬(LinearMap.ker ℓ).toAffineSubspace ≤ P j) → φ u ∉ P j)
    (hcross : ∀ α ⊆ T, ∀ β ⊆ T, α.card = 3 → β.card = 3 → ¬α ⊆ Bv → ¬β ⊆ Bv →
      Disjoint α β → ∀ j, ¬(LinearMap.ker ℓ).toAffineSubspace ≤ P j →
        ∀ w w' : ι → ℝ, (∀ u ∈ α, 0 < w u) → ∑ u ∈ α, w u = 1 → (∀ u ∈ β, 0 < w' u) →
          ∑ u ∈ β, w' u = 1 → ∑ u ∈ α, w u • φ u = ∑ u ∈ β, w' u • φ u →
            ∑ u ∈ α, w u • φ u ∈ P j →
              ¬affineSpan ℝ (φ '' ↑α) ⊓ affineSpan ℝ (φ '' ↑β) ≤ P j) :
    ∃ B : Set (EuclideanSpace ℝ (Fin 3)), dimH B < 3 ∧ ∀ x, x ∉ B →
      ∀ α ⊆ insert v T, ∀ β ⊆ insert v T, α.card = 3 → β.card = 3 → ¬α ⊆ Bv → ¬β ⊆ Bv →
        Disjoint α β → ∀ j, ¬(LinearMap.ker ℓ).toAffineSubspace ≤ P j →
          ∀ w w' : ι → ℝ, (∀ u ∈ α, 0 < w u) → ∑ u ∈ α, w u = 1 → (∀ u ∈ β, 0 < w' u) →
            ∑ u ∈ β, w' u = 1 →
            ∑ u ∈ α, w u • Function.update φ v x u =
              ∑ u ∈ β, w' u • Function.update φ v x u →
              ∑ u ∈ α, w u • Function.update φ v x u ∈ P j →
                ¬affineSpan ℝ (Function.update φ v x '' ↑α) ⊓
                  affineSpan ℝ (Function.update φ v x '' ↑β) ≤ P j := by
  have hsubT : ∀ γ ⊆ insert v T, v ∉ γ → γ ⊆ T := fun γ hγ hv u hu =>
    (Finset.mem_insert.mp (hγ hu)).resolve_left fun h => hv (h ▸ hu)
  have hsumeq : ∀ (γ : Finset ι), v ∉ γ → ∀ (w : ι → ℝ) (x : EuclideanSpace ℝ (Fin 3)),
      ∑ u ∈ γ, w u • Function.update φ v x u = ∑ u ∈ γ, w u • φ u := fun γ hv w x =>
    Finset.sum_congr rfl fun u hu => by rw [Function.update_of_ne (fun h : u = v => hv (h ▸ hu))]
  have himgeq : ∀ (γ : Finset ι), v ∉ γ → ∀ x : EuclideanSpace ℝ (Fin 3),
      Function.update φ v x '' ↑γ = φ '' ↑γ := fun γ hv x =>
    image_congr fun u hu => Function.update_of_ne (fun h : u = v => hv (h ▸ hu)) x φ
  have hbad : ∀ γ δ : Finset ι, v ∈ γ → v ∉ δ → γ ⊆ insert v T → δ ⊆ T → γ.card = 3 →
      δ.card = 3 → ¬δ ⊆ Bv → ∀ j, ¬(LinearMap.ker ℓ).toAffineSubspace ≤ P j →
      ∃ B : Set (EuclideanSpace ℝ (Fin 3)), dimH B < 3 ∧ ∀ x, x ∉ B →
        ∀ w w' : ι → ℝ, ∑ u ∈ γ, w u = 1 → ∑ u ∈ δ, w' u = 1 →
          ∑ u ∈ γ, w u • Function.update φ v x u =
            ∑ u ∈ δ, w' u • Function.update φ v x u →
            ¬affineSpan ℝ (Function.update φ v x '' ↑γ) ⊓
              affineSpan ℝ (Function.update φ v x '' ↑δ) ≤ P j := by
    intro γ δ hvγ hvδ hγ hδ h3γ h3δ hδB j hker
    obtain ⟨a₁, a₂, ha₁₂, hγe⟩ := Finset.card_eq_two.mp
      (by rw [Finset.card_erase_of_mem hvγ, h3γ] : (γ.erase v).card = 2)
    have hT : ∀ {u : ι}, u ∈ γ.erase v → u ∈ T := fun hu =>
      (Finset.mem_insert.mp (hγ (Finset.mem_of_mem_erase hu))).resolve_left
        (Finset.ne_of_mem_erase hu)
    have ha₁ : a₁ ∈ γ.erase v := by
      rw [hγe]
      exact Finset.mem_insert_self _ _
    have ha₂ : a₂ ∈ γ.erase v := by
      rw [hγe]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hA2 := hind {a₁, a₂} (by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact hT ha₁
      · exact hT ha₂) (Finset.card_le_two.trans (by norm_num))
    have hne : φ a₁ ≠ φ a₂ := ne_of_affineIndependent_of_mem hA2 (by simp) (by simp) ha₁₂
    have ha₁P : φ a₁ ∉ P j := hplane a₁ (hT ha₁) j fun _ => hker
    have hδind := hind δ hδ h3δ.le
    obtain ⟨b, hbδ, hbB⟩ := Finset.not_subset.mp hδB
    have hδrank := finrank_direction_affineSpan_image_add_one_of_affineIndependent hδind
      ⟨b, hbδ⟩
    have hbP : φ b ∉ P j := hplane b (hδ hbδ) j fun h => absurd h hbB
    have hnle : ¬affineSpan ℝ (φ '' ↑δ) ≤ P j := fun hle =>
      hbP (hle (subset_affineSpan ℝ _ (mem_image_of_mem φ hbδ)))
    have hδP : Module.finrank ℝ (affineSpan ℝ (φ '' ↑δ) ⊓ P j).direction ≤ 1 := by
      have := finrank_direction_inf_lt_of_not_le (by omega) hnle
      rw [inf_comm]
      omega
    refine ⟨(line[ℝ, φ a₁, φ a₂] : Set (EuclideanSpace ℝ (Fin 3))) ∪
      affineSpan ℝ (insert (φ a₁) ((affineSpan ℝ (φ '' ↑δ) ⊓ P j :
        AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3)))),
      ?_, ?_⟩
    · rw [dimH_union]
      refine max_lt ?_ ?_
      · refine dimH_lt_three_of_finrank_direction_le_two _ ?_
        rw [direction_affineSpan]
        exact (finrank_vectorSpan_pair_le_one _ _).trans (by norm_num)
      · refine dimH_lt_three_of_finrank_direction_le_two _ ?_
        rw [direction_affineSpan]
        have := finrank_vectorSpan_insert_le (affineSpan ℝ (φ '' ↑δ) ⊓ P j) (φ a₁)
        omega
    · intro x hx w w' hw1 hw'1 heq
      exact not_inf_le_of_notMem_affineSpan_insert_inf hvγ hγe hvδ finrank_euclideanSpace_fin φ
        (P j) hne ha₁P (by omega) hδP (fun h => hx (Or.inl h)) (fun h => hx (Or.inr h)) hw1
        hw'1 heq
  have hK : {k : Finset ι × Finset ι × ιP | k.1 ⊆ insert v T ∧ k.2.1 ⊆ insert v T}.Finite :=
    ((insert v T).powerset.finite_toSet.prod
      ((insert v T).powerset.finite_toSet.prod finite_univ)).subset
      fun k hk => ⟨Finset.mem_powerset.mpr hk.1, Finset.mem_powerset.mpr hk.2, mem_univ _⟩
  refine (exists_dimH_inter_lt_forall_of_finite hK univ (c := 3) (by norm_num)
    (fun k x => k.1.card = 3 → k.2.1.card = 3 → ¬k.1 ⊆ Bv → ¬k.2.1 ⊆ Bv →
      Disjoint k.1 k.2.1 → ¬(LinearMap.ker ℓ).toAffineSubspace ≤ P k.2.2 →
        ∀ w w' : ι → ℝ, (∀ u ∈ k.1, 0 < w u) → ∑ u ∈ k.1, w u = 1 →
          (∀ u ∈ k.2.1, 0 < w' u) → ∑ u ∈ k.2.1, w' u = 1 →
          ∑ u ∈ k.1, w u • Function.update φ v x u =
            ∑ u ∈ k.2.1, w' u • Function.update φ v x u →
            ∑ u ∈ k.1, w u • Function.update φ v x u ∈ P k.2.2 →
              ¬affineSpan ℝ (Function.update φ v x '' ↑k.1) ⊓
                affineSpan ℝ (Function.update φ v x '' ↑k.2.1) ≤ P k.2.2) ?_).elim fun B hBB =>
    ⟨B, by simpa using hBB.1, fun x hx α hα β hβ h3α h3β hαB hβB hd j =>
      hBB.2 x (mem_univ x) hx (α, β, j) ⟨hα, hβ⟩ h3α h3β hαB hβB hd⟩
  rintro ⟨α, β, j⟩ ⟨hα, hβ⟩
  change α ⊆ insert v T at hα
  change β ⊆ insert v T at hβ
  dsimp only
  by_cases hvα : v ∈ α <;> by_cases hvβ : v ∈ β
  · exact ⟨∅, by simp, fun x _ _ _ _ _ _ hd => absurd hvβ (Finset.disjoint_left.mp hd hvα)⟩
  · by_cases hk : α.card = 3 ∧ β.card = 3 ∧ ¬β ⊆ Bv ∧ ¬(LinearMap.ker ℓ).toAffineSubspace ≤ P j
    · obtain ⟨h3α, h3β, hβB, hker⟩ := hk
      obtain ⟨A, hA, hAx⟩ := hbad α β hvα hvβ hα (hsubT β hβ hvβ) h3α h3β hβB j hker
      exact ⟨A, by rwa [inter_univ], fun x _ hx _ _ _ _ _ _ w w' _ hw1 _ hw'1 heq _ =>
        hAx x hx w w' hw1 hw'1 heq⟩
    · exact ⟨∅, by simp, fun x _ _ h3α h3β _ hβB _ hker => absurd ⟨h3α, h3β, hβB, hker⟩ hk⟩
  · by_cases hk : α.card = 3 ∧ β.card = 3 ∧ ¬α ⊆ Bv ∧ ¬(LinearMap.ker ℓ).toAffineSubspace ≤ P j
    · obtain ⟨h3α, h3β, hαB, hker⟩ := hk
      obtain ⟨A, hA, hAx⟩ := hbad β α hvβ hvα hβ (hsubT α hα hvα) h3β h3α hαB j hker
      refine ⟨A, by rwa [inter_univ], fun x _ hx _ _ _ _ _ _ w w' _ hw1 _ hw'1 heq _ => ?_⟩
      rw [inf_comm]
      exact hAx x hx w' w hw'1 hw1 heq.symm
    · exact ⟨∅, by simp, fun x _ _ h3α h3β hαB _ _ hker => absurd ⟨h3α, h3β, hαB, hker⟩ hk⟩
  · refine ⟨∅, by simp, fun x _ _ h3α h3β hαB hβB hd hker w w' hw hw1 hw' hw'1 heq hzP => ?_⟩
    rw [himgeq α hvα x, himgeq β hvβ x]
    rw [hsumeq α hvα w x] at heq hzP
    rw [hsumeq β hvβ w' x] at heq
    exact hcross α (hsubT α hα hvα) β (hsubT β hβ hvβ) h3α h3β hαB hβB hd j hker w w' hw hw1
      hw' hw'1 heq hzP

theorem exists_dimH_lt_skeleton_update_boundary {ιS : Type*} [Finite ιS] {Bv T : Finset ι}
    {v : ι} (hvB : v ∈ Bv) (hTB : T ⊆ Bv) (φ : ι → EuclideanSpace ℝ (Fin 3))
    (S : ιS → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))
    (hline : ∀ u ∈ T, ∀ j, φ u ∉ S j)
    (hskel : ∀ α ⊆ T, ∀ β ⊆ T,
      ((α.card = 3 ∧ β.card = 3 ∧ ¬α ⊆ Bv ∧ ¬β ⊆ Bv ∧ (α ∩ β).card ≤ 1) ∨
        (α.card = 3 ∧ ¬α ⊆ Bv ∧ β.card = 2 ∧ Disjoint α β) ∨
        (α.card = 2 ∧ β.card = 2 ∧ α ⊆ Bv ∧ β ⊆ Bv ∧ Disjoint α β)) →
      ∀ j (w w' : ι → ℝ), (∀ u ∈ α, 0 < w u) → ∑ u ∈ α, w u = 1 → (∀ u ∈ β, 0 < w' u) →
        ∑ u ∈ β, w' u = 1 → ∑ u ∈ α, w u • φ u = ∑ u ∈ β, w' u • φ u →
          ∑ u ∈ α, w u • φ u ∉ S j) :
    ∃ B : Set (EuclideanSpace ℝ (Fin 3)), dimH B < 2 ∧ ∀ x, x ∉ B →
      ∀ α ⊆ insert v T, ∀ β ⊆ insert v T,
        ((α.card = 3 ∧ β.card = 3 ∧ ¬α ⊆ Bv ∧ ¬β ⊆ Bv ∧ (α ∩ β).card ≤ 1) ∨
          (α.card = 3 ∧ ¬α ⊆ Bv ∧ β.card = 2 ∧ Disjoint α β) ∨
          (α.card = 2 ∧ β.card = 2 ∧ α ⊆ Bv ∧ β ⊆ Bv ∧ Disjoint α β)) →
        ∀ j (w w' : ι → ℝ), (∀ u ∈ α, 0 < w u) → ∑ u ∈ α, w u = 1 → (∀ u ∈ β, 0 < w' u) →
          ∑ u ∈ β, w' u = 1 →
          ∑ u ∈ α, w u • Function.update φ v x u = ∑ u ∈ β, w' u • Function.update φ v x u →
            ∑ u ∈ α, w u • Function.update φ v x u ∉ S j := by
  have hsubT : ∀ γ ⊆ insert v T, v ∉ γ → γ ⊆ T := fun γ hγ hv u hu =>
    (Finset.mem_insert.mp (hγ hu)).resolve_left fun h => hv (h ▸ hu)
  have hins : ∀ γ ⊆ insert v T, γ ⊆ Bv := fun γ hγ u hu =>
    (Finset.mem_insert.mp (hγ hu)).elim (fun h => h ▸ hvB) fun h => hTB h
  have hsumeq : ∀ (γ : Finset ι), v ∉ γ → ∀ (w : ι → ℝ) (x : EuclideanSpace ℝ (Fin 3)),
      ∑ u ∈ γ, w u • Function.update φ v x u = ∑ u ∈ γ, w u • φ u := fun γ hv w x =>
    Finset.sum_congr rfl fun u hu => by rw [Function.update_of_ne (fun h : u = v => hv (h ▸ hu))]
  have hsub2 : ∀ γ ⊆ T, γ.card = 2 → ∀ j,
      ((S j : Set (EuclideanSpace ℝ (Fin 3))) ∩ affineSpan ℝ (φ '' ↑γ)).Subsingleton := by
    intro γ hγ h2 j
    obtain ⟨b, hb⟩ : γ.Nonempty := by
      rw [← Finset.card_pos, h2]
      norm_num
    have hrank : Module.finrank ℝ (affineSpan ℝ (φ '' ↑γ)).direction ≤ 1 := by
      have := finrank_direction_affineSpan_image_lt_card ⟨b, hb⟩ φ
      omega
    have hnle : ¬affineSpan ℝ (φ '' ↑γ) ≤ S j := fun hle =>
      hline b (hγ hb) j (hle (subset_affineSpan ℝ _ (mem_image_of_mem φ hb)))
    rw [inter_comm]
    exact inter_subsingleton_of_not_le hrank hnle
  have hK : {k : Finset ι × Finset ι × ιS | k.1 ⊆ insert v T ∧ k.2.1 ⊆ insert v T}.Finite :=
    ((insert v T).powerset.finite_toSet.prod
      ((insert v T).powerset.finite_toSet.prod finite_univ)).subset
      fun k hk => ⟨Finset.mem_powerset.mpr hk.1, Finset.mem_powerset.mpr hk.2, mem_univ _⟩
  refine (exists_dimH_inter_lt_forall_of_finite hK univ (c := 2) (by norm_num)
    (fun k x => ((k.1.card = 3 ∧ k.2.1.card = 3 ∧ ¬k.1 ⊆ Bv ∧ ¬k.2.1 ⊆ Bv ∧
        (k.1 ∩ k.2.1).card ≤ 1) ∨
        (k.1.card = 3 ∧ ¬k.1 ⊆ Bv ∧ k.2.1.card = 2 ∧ Disjoint k.1 k.2.1) ∨
        (k.1.card = 2 ∧ k.2.1.card = 2 ∧ k.1 ⊆ Bv ∧ k.2.1 ⊆ Bv ∧ Disjoint k.1 k.2.1)) →
      ∀ (w w' : ι → ℝ), (∀ u ∈ k.1, 0 < w u) → ∑ u ∈ k.1, w u = 1 →
        (∀ u ∈ k.2.1, 0 < w' u) → ∑ u ∈ k.2.1, w' u = 1 →
        ∑ u ∈ k.1, w u • Function.update φ v x u =
          ∑ u ∈ k.2.1, w' u • Function.update φ v x u →
          ∑ u ∈ k.1, w u • Function.update φ v x u ∉ S k.2.2) ?_).elim fun B hBB =>
    ⟨B, by simpa using hBB.1, fun x hx α hα β hβ hk j w w' =>
      hBB.2 x (mem_univ x) hx (α, β, j) ⟨hα, hβ⟩ hk w w'⟩
  rintro ⟨α, β, j⟩ ⟨hα, hβ⟩
  change α ⊆ insert v T at hα
  change β ⊆ insert v T at hβ
  dsimp only
  have hαB := hins α hα
  have hβB := hins β hβ
  by_cases hk : α.card = 2 ∧ β.card = 2 ∧ Disjoint α β
  · obtain ⟨h2α, h2β, hd⟩ := hk
    by_cases hvα : v ∈ α
    · have hvβ : v ∉ β := fun h => Finset.disjoint_left.mp hd hvα h
      obtain ⟨A, hA, hAx⟩ := exists_affineSubspace_sum_smul_notMem_of_inter_subsingleton hvα hvβ
        φ (S j) (hsub2 β (hsubT β hβ hvβ) h2β j)
      exact ⟨A, by rw [inter_univ]; exact dimH_lt_two_of_finrank_direction_le_one A (by omega),
        fun x _ hx _ w w' hw hw1 _ hw'1 heq => hAx x hx w w' hw hw1 hw'1 heq⟩
    · by_cases hvβ : v ∈ β
      · obtain ⟨A, hA, hAx⟩ := exists_affineSubspace_sum_smul_notMem_of_inter_subsingleton hvβ
          hvα φ (S j) (hsub2 α (hsubT α hα hvα) h2α j)
        refine ⟨A, by rw [inter_univ]; exact dimH_lt_two_of_finrank_direction_le_one A (by omega),
          fun x _ hx _ w w' _ hw1 hw' hw'1 heq => ?_⟩
        rw [heq]
        exact hAx x hx w' w hw' hw'1 hw1 heq.symm
      · refine ⟨∅, by simp, fun x _ _ hk w w' hw hw1 hw' hw'1 heq => ?_⟩
        rw [hsumeq α hvα w x] at heq ⊢
        rw [hsumeq β hvβ w' x] at heq
        exact hskel α (hsubT α hα hvα) β (hsubT β hβ hvβ) hk j w w' hw hw1 hw' hw'1 heq
  · refine ⟨∅, by simp, fun x _ _ hk' => ?_⟩
    rcases hk' with ⟨_, _, h, _⟩ | ⟨_, h, _⟩ | ⟨h2α, h2β, _, _, hd⟩
    · exact absurd hαB h
    · exact absurd hαB h
    · exact absurd ⟨h2α, h2β, hd⟩ hk

end Clauses

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/GenericPlacementClauses.lean ======
