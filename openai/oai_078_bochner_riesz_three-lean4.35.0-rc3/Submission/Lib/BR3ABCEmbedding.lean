import Mathlib
import ChallengeDeps

/-!
# Abstract ABC configurations embed into strip-cell models

The local strip-cell model of the tree (the predicate `M` frozen in o135 and o163, here
`StripModel`, spelled exactly as there) only asks for the existence of *some* finite point
configuration.  Every abstract weighted ABC configuration at scale `r` (`ABCConfig`) can be
realized as such a configuration (`stripModel_of_ABCConfig`), and a strip model with
tolerance `h'` is a raw (signed, direction-averaged) model with tolerance `h ≥ 5h'`
(`rawModel_of_stripModel`, the model `A` frozen in o173).

* heights `α ∈ A` are integer fine bins (`#A ≤ r^(-a-2h)`),
* positions `β ∈ B ⊆ [0,1/2]` carry a probability law `ν` with a `b`-ball bound,
* directions `t k ∈ [0,1]` carry a probability law `ω` with a `g`-ball bound,
* for every direction of positive weight, the relation `G k ⊆ A × B` has few
  `t k`-projections `⌊α + 1/2 + t k β / r⌋` and `ν`-mass `≥ r^h` of rich fibers.

The realization uses the points `(β, rβ + r²(α+1/2))`, base slope `u = r`, slopes
`v k = r(1 - t k)` and base strip `0`.  All points lie in one row of `r`-cells, so a cell
is determined by the column `⌊β/r⌋`.

Own code of session x0597 (o163, branch x0597); first written in
`Submission/Obl/br3_eps_regular_pin_chart/Embedding.lean` there.
-/

namespace Submission.Lib.BR3ABCEmbedding

open Finset

/-- The strip-cell model, spelled exactly as the predicate `M` of o135 and o163. -/
def StripModel : ℝ → ℝ → ℝ → ℝ → ℝ → Prop :=
  fun a b g h r : ℝ => ∃ (Y P : Finset (EuclideanSpace ℝ (Fin 2))) (μ : EuclideanSpace ℝ (Fin 2) → ℝ) (K : Finset ℕ) (v ω : ℕ → ℝ) (Q : ℕ → Finset (EuclideanSpace ℝ (Fin 2))) (u : ℝ) (i : ℤ), u ∈ Set.Icc (0 : ℝ) 1 ∧ Y ⊆ P ∧ (∀ x ∈ P, x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ x ∈ Y, 0 ≤ μ x ∧ ⌊(x 1-u*x 0)/r⌋ = i) ∧ (∑ x ∈ Y, μ x) = 1 ∧ (∀ j : ℤ, ((((P.filter (fun x => ⌊(x 1-u*x 0)/r⌋ = j)).image (fun x => ⌊(x 1-u*x 0)/(r*r)⌋)).card : ℝ)) ≤ r ^ (-a-2*h)) ∧ (∀ k ∈ K, 0 ≤ ω k ∧ v k ∈ Set.Icc (0 : ℝ) 1 ∧ v k ∈ Set.Icc (u-r) u ∧ (∀ x ∈ Q k, x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1)) ∧ (∑ k ∈ K, ω k) = 1 ∧ (∀ z R : ℝ, r ≤ R → R ≤ 1 → ∑ x ∈ Y.filter (fun x => |x 0-z| ≤ R), μ x ≤ r ^ (-5*h) * R ^ b) ∧ (∀ z R : ℝ, r ≤ R → R ≤ 1 → ∑ k ∈ K.filter (fun k => |(u-v k)/r-z| ≤ R), ω k ≤ r ^ (-5*h) * R ^ g) ∧ (∀ k ∈ K, 0 < ω k → ∀ j : ℤ, ((((Q k).filter (fun x => ⌊(x 1-v k*x 0)/r⌋ = j)).image (fun x => ⌊(x 1-v k*x 0)/(r*r)⌋)).card : ℝ) ≤ r ^ (-a-2*h)) ∧ (∀ k ∈ K, 0 < ω k → r ^ h ≤ ∑ y ∈ Y.filter (fun y => r ^ (-a+h) ≤ ((((P ∩ Q k).filter (fun x => (fun j : Fin 2 => ⌊x j/r⌋) = (fun j : Fin 2 => ⌊y j/r⌋))).image (fun x => ⌊(x 1-u*x 0)/(r*r)⌋)).card : ℝ)), μ y)

/-- The raw (signed, direction-averaged) model, spelled exactly as the predicate `A` of
o173. -/
def RawModel : ℝ → ℝ → ℝ → ℝ → ℝ → Prop :=
  fun a b g h r : ℝ => ∃ (Y P : Finset (EuclideanSpace ℝ (Fin 2))) (μ : EuclideanSpace ℝ (Fin 2) → ℝ) (K : Finset ℕ) (v ω : ℕ → ℝ) (Q : ℕ → Finset (EuclideanSpace ℝ (Fin 2))) (u : ℝ) (i : ℤ), |u| ≤ 1 ∧ Y ⊆ P ∧ (∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) ∧ (∀ x ∈ Y, 0 ≤ μ x ∧ ⌊(x 1-u*x 0)/r⌋ = i) ∧ (∑ x ∈ Y, μ x) = 1 ∧ (∀ j : ℤ, ((((P.filter (fun x => ⌊(x 1-u*x 0)/r⌋ = j)).image (fun x => ⌊(x 1-u*x 0)/(r*r)⌋)).card : ℝ)) ≤ r ^ (-a-h)) ∧ (∀ k ∈ K, 0 ≤ ω k ∧ |v k| ≤ 1 ∧ |v k-u| ≤ r ∧ (∀ x ∈ Q k, |x 0| ≤ 1 ∧ |x 1| ≤ 1)) ∧ (∑ k ∈ K, ω k) = 1 ∧ (∀ z R : ℝ, r ≤ R → R ≤ 1 → ∑ x ∈ Y.filter (fun x => |x 0-z| ≤ R), μ x ≤ r ^ (-h) * R ^ b) ∧ (∀ z R : ℝ, r ≤ R → R ≤ 1 → ∑ k ∈ K.filter (fun k => |(u-v k)/r-z| ≤ R), ω k ≤ r ^ (-h) * R ^ g) ∧ (∀ k ∈ K, 0 < ω k → ∀ j : ℤ, ((((Q k).filter (fun x => ⌊(x 1-v k*x 0)/r⌋ = j)).image (fun x => ⌊(x 1-v k*x 0)/(r*r)⌋)).card : ℝ) ≤ r ^ (-a-h)) ∧ (r ^ h ≤ ∑ k ∈ K, ω k * ∑ y ∈ Y.filter (fun y => r ^ (-a+h) ≤ ((((P ∩ Q k).filter (fun x => (fun j : Fin 2 => ⌊x j/r⌋) = (fun j : Fin 2 => ⌊y j/r⌋))).image (fun x => ⌊(x 1-u*x 0)/(r*r)⌋)).card : ℝ)), μ y)


open Finset

/-- Abstract weighted ABC configuration at scale `r`, in the normalization used by the
embedding into the strip-cell model. -/
def ABCConfig (a b g h r : ℝ) : Prop :=
  ∃ (A : Finset ℤ) (B : Finset ℝ) (ν : ℝ → ℝ) (K : Finset ℕ) (t ω : ℕ → ℝ)
    (G : ℕ → Finset (ℤ × ℝ)),
    A.Nonempty ∧
    (∀ α ∈ A, 0 ≤ α ∧ ((α : ℝ) + 1) * r ≤ 1/2) ∧
    ((A.card : ℝ) ≤ r ^ (-a-2*h)) ∧
    (∀ β ∈ B, 0 ≤ β ∧ β ≤ 1/2) ∧
    (∀ β ∈ B, 0 ≤ ν β) ∧ (∑ β ∈ B, ν β) = 1 ∧
    (∀ z R : ℝ, r ≤ R → R ≤ 1 →
      ∑ β ∈ B.filter (fun β => |β - z| ≤ R), ν β ≤ r ^ (-5*h) * R ^ b) ∧
    (∀ k ∈ K, 0 ≤ ω k ∧ 0 ≤ t k ∧ t k ≤ 1 ∧ G k ⊆ A ×ˢ B) ∧ (∑ k ∈ K, ω k) = 1 ∧
    (∀ z R : ℝ, r ≤ R → R ≤ 1 →
      ∑ k ∈ K.filter (fun k => |t k - z| ≤ R), ω k ≤ r ^ (-5*h) * R ^ g) ∧
    (∀ k ∈ K, 0 < ω k →
      (((G k).image (fun p => ⌊(p.1 : ℝ) + 1/2 + t k * p.2 / r⌋)).card : ℝ) ≤
        r ^ (-a-2*h) ∧
      r ^ h ≤ ∑ β ∈ B.filter (fun β =>
        r ^ (-a+h) ≤ (((G k).filter (fun p => p.2 = β)).card : ℝ)), ν β)

/-- The realizing point of the height `α` over the position `β`. -/
noncomputable def embedPt (r : ℝ) (α : ℤ) (β : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[β, r * β + r * r * ((α : ℝ) + 1/2)]

@[simp] lemma embedPt_zero (r : ℝ) (α : ℤ) (β : ℝ) : embedPt r α β 0 = β := by
  simp [embedPt]

@[simp] lemma embedPt_one (r : ℝ) (α : ℤ) (β : ℝ) :
    embedPt r α β 1 = r * β + r * r * ((α : ℝ) + 1/2) := by
  simp [embedPt]

lemma floor_int_add_half (α : ℤ) : ⌊(α : ℝ) + 1/2⌋ = α := by
  rw [Int.floor_intCast_add]
  norm_num

section geometry

variable {r : ℝ} (hr : 0 < r)
include hr

omit hr in
lemma base_proj (α : ℤ) (β : ℝ) :
    embedPt r α β 1 - r * embedPt r α β 0 = r * r * ((α : ℝ) + 1/2) := by
  simp only [embedPt_zero, embedPt_one]; ring

lemma base_fine (α : ℤ) (β : ℝ) :
    ⌊(embedPt r α β 1 - r * embedPt r α β 0) / (r * r)⌋ = α := by
  rw [base_proj]
  have : r * r * ((α : ℝ) + 1/2) / (r * r) = (α : ℝ) + 1/2 := by
    field_simp
  rw [this, floor_int_add_half]

lemma base_strip (α : ℤ) (β : ℝ) (hα : 0 ≤ α) (hαr : ((α : ℝ) + 1) * r ≤ 1/2) :
    ⌊(embedPt r α β 1 - r * embedPt r α β 0) / r⌋ = 0 := by
  rw [base_proj]
  have hα' : (0 : ℝ) ≤ α := by exact_mod_cast hα
  have h1 : r * r * ((α : ℝ) + 1/2) / r = r * ((α : ℝ) + 1/2) := by
    field_simp
  rw [h1, Int.floor_eq_iff]
  constructor
  · simp only [Int.cast_zero]; positivity
  · simp only [Int.cast_zero, zero_add]; nlinarith

omit hr in
lemma dir_proj (α : ℤ) (β t : ℝ) :
    embedPt r α β 1 - r * (1 - t) * embedPt r α β 0 =
      r * r * ((α : ℝ) + 1/2) + r * t * β := by
  simp only [embedPt_zero, embedPt_one]; ring

lemma dir_fine (α : ℤ) (β t : ℝ) :
    ⌊(embedPt r α β 1 - r * (1 - t) * embedPt r α β 0) / (r * r)⌋ =
      ⌊(α : ℝ) + 1/2 + t * β / r⌋ := by
  rw [dir_proj]
  congr 1
  field_simp

lemma row_cell (α : ℤ) (β : ℝ) (hα : 0 ≤ α) (hαr : ((α : ℝ) + 1) * r ≤ 1/2)
    (hβ : 0 ≤ β) (hβ2 : β ≤ 1/2) :
    ⌊embedPt r α β 1 / r⌋ = 0 := by
  have hα' : (0 : ℝ) ≤ α := by exact_mod_cast hα
  have h1 : embedPt r α β 1 / r = β + r * ((α : ℝ) + 1/2) := by
    rw [embedPt_one]; field_simp
  rw [h1, Int.floor_eq_iff]
  constructor
  · simp only [Int.cast_zero]; positivity
  · simp only [Int.cast_zero, zero_add]; nlinarith

lemma coord_mem (α : ℤ) (β : ℝ) (hα : 0 ≤ α) (hαr : ((α : ℝ) + 1) * r ≤ 1/2)
    (hβ : 0 ≤ β) (hβ2 : β ≤ 1/2) (hr1 : r ≤ 1) :
    embedPt r α β 0 ∈ Set.Icc (0 : ℝ) 1 ∧ embedPt r α β 1 ∈ Set.Icc (0 : ℝ) 1 := by
  have hα' : (0 : ℝ) ≤ α := by exact_mod_cast hα
  refine ⟨⟨by simpa using hβ, by simp; linarith⟩, ⟨?_, ?_⟩⟩
  · rw [embedPt_one]; positivity
  · rw [embedPt_one]; nlinarith

end geometry

lemma embedPt_injective_snd {r : ℝ} {α α' : ℤ} {β β' : ℝ}
    (h : embedPt r α β = embedPt r α' β') : β = β' := by
  have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h
  simpa using this

/-- Every abstract ABC configuration at a scale `0 < r ≤ 1/4` is a strip-cell model. -/
theorem stripModel_of_ABCConfig {a b g h r : ℝ} (hr : 0 < r) (hr4 : r ≤ 1/4)
    (hcfg : ABCConfig a b g h r) :
    StripModel a b g h r := by
  classical
  obtain ⟨A, B, ν, K, t, ω, G, hAne, hA, hAcard, hB, hν0, hν1, hνball, hK, hω1, hωball,
    hG⟩ := hcfg
  have hr1 : r ≤ 1 := by linarith
  have hr0 : r ≠ 0 := hr.ne'
  set α₀ : ℤ := A.min' hAne with hα₀def
  have hα₀ : α₀ ∈ A := A.min'_mem hAne
  let E : ℤ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p => embedPt r p.1 p.2
  let Y : Finset (EuclideanSpace ℝ (Fin 2)) := B.image (fun β => embedPt r α₀ β)
  let PM : Finset (EuclideanSpace ℝ (Fin 2)) := (A ×ˢ B).image E
  let μ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x => ν (x 0)
  let v : ℕ → ℝ := fun k => r * (1 - t k)
  let QM : ℕ → Finset (EuclideanSpace ℝ (Fin 2)) := fun k => (G k).image E
  have hYinj : Set.InjOn (fun β => embedPt r α₀ β) (B : Set ℝ) := by
    intro β _ β' _ h
    exact embedPt_injective_snd h
  -- membership facts
  have hPM : ∀ x ∈ PM, ∃ α ∈ A, ∃ β ∈ B, x = embedPt r α β := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    obtain ⟨hp1, hp2⟩ := mem_product.mp hp
    exact ⟨p.1, hp1, p.2, hp2, rfl⟩
  have hQM : ∀ k ∈ K, QM k ⊆ PM := by
    intro k hk x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨p, (hK k hk).2.2.2 hp, rfl⟩
  have hYPM : Y ⊆ PM := by
    intro x hx
    obtain ⟨β, hβ, rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨(α₀, β), mem_product.mpr ⟨hα₀, hβ⟩, rfl⟩
  have hsumY : ∀ S : Finset ℝ, S ⊆ B →
      ∑ x ∈ S.image (fun β => embedPt r α₀ β), μ x = ∑ β ∈ S, ν β := by
    intro S hS
    rw [sum_image]
    · simp [μ]
    · intro β hβ β' hβ' h
      exact embedPt_injective_snd h
  refine ⟨Y, PM, μ, K, v, ω, QM, r, 0, ⟨hr.le, hr1⟩, hYPM, ?_, ?_, ?_, ?_, ?_, hω1, ?_, ?_, ?_,
    ?_⟩
  · -- all points in the unit square
    intro x hx
    obtain ⟨α, hα, β, hβ, rfl⟩ := hPM x hx
    exact coord_mem hr α β (hA α hα).1 (hA α hα).2 (hB β hβ).1 (hB β hβ).2 hr1
  · -- Y lies in base strip 0
    intro y hy
    obtain ⟨β, hβ, rfl⟩ := mem_image.mp hy
    refine ⟨hν0 _ (by simpa using hβ), ?_⟩
    exact base_strip hr α₀ β (hA α₀ hα₀).1 (hA α₀ hα₀).2
  · -- μ is a probability
    rw [hsumY B (subset_refl _)]; exact hν1
  · -- base projection count
    intro j
    calc (((PM.filter (fun x => ⌊(x 1 - r * x 0) / r⌋ = j)).image
            (fun x => ⌊(x 1 - r * x 0) / (r * r)⌋)).card : ℝ)
        ≤ ((PM.image (fun x => ⌊(x 1 - r * x 0) / (r * r)⌋)).card : ℝ) := by
          exact_mod_cast card_le_card (image_subset_image (filter_subset _ _))
      _ ≤ (A.card : ℝ) := by
          apply Nat.cast_le.mpr
          apply card_le_card
          intro z hz
          obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
          obtain ⟨α, hα, β, hβ, rfl⟩ := hPM x hx
          rw [base_fine hr]; exact hα
      _ ≤ _ := hAcard
  · -- direction data
    intro k hk
    obtain ⟨hωk, ht0, ht1, hGk⟩ := hK k hk
    refine ⟨hωk, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · show 0 ≤ r * (1 - t k); nlinarith
    · show r * (1 - t k) ≤ 1; nlinarith
    · show r - r ≤ r * (1 - t k); nlinarith
    · show r * (1 - t k) ≤ r; nlinarith
    · intro x hx
      obtain ⟨α, hα, β, hβ, rfl⟩ := hPM x (hQM k hk hx)
      exact coord_mem hr α β (hA α hα).1 (hA α hα).2 (hB β hβ).1 (hB β hβ).2 hr1
  · -- longitudinal ball bound
    intro z R hR hR1
    have hfilt : Y.filter (fun x => |x 0 - z| ≤ R) =
        (B.filter (fun β => |β - z| ≤ R)).image (fun β => embedPt r α₀ β) := by
      rw [filter_image]
      congr 1
    rw [hfilt, hsumY _ (filter_subset _ _)]
    exact hνball z R hR hR1
  · -- direction ball bound
    intro z R hR hR1
    have hfilt : K.filter (fun k => |(r - v k) / r - z| ≤ R) =
        K.filter (fun k => |t k - z| ≤ R) := by
      apply filter_congr
      intro k _
      have : (r - r * (1 - t k)) / r = t k := by field_simp; ring
      simp only [v, this]
    rw [hfilt]
    exact hωball z R hR hR1
  · -- direction projection counts
    intro k hk hωk j
    calc ((((QM k).filter (fun x => ⌊(x 1 - v k * x 0) / r⌋ = j)).image
            (fun x => ⌊(x 1 - v k * x 0) / (r * r)⌋)).card : ℝ)
        ≤ (((QM k).image (fun x => ⌊(x 1 - v k * x 0) / (r * r)⌋)).card : ℝ) := by
          exact_mod_cast card_le_card (image_subset_image (filter_subset _ _))
      _ = (((G k).image (fun p => ⌊(p.1 : ℝ) + 1/2 + t k * p.2 / r⌋)).card : ℝ) := by
          congr 2
          rw [image_image]
          apply image_congr
          intro p _
          simp only [Function.comp, E, v]
          exact dir_fine hr p.1 p.2 (t k)
      _ ≤ _ := (hG k hk hωk).1
  · -- rich common-cell mass
    intro k hk hωk
    have hGk := (hK k hk).2.2.2
    refine (hG k hk hωk).2.trans ?_
    rw [← hsumY _ (filter_subset _ _)]
    apply sum_le_sum_of_subset_of_nonneg
    · intro y hy
      obtain ⟨β, hβ, rfl⟩ := mem_image.mp hy
      obtain ⟨hβB, hrich⟩ := mem_filter.mp hβ
      refine mem_filter.mpr ⟨mem_image.mpr ⟨β, hβB, rfl⟩, hrich.trans ?_⟩
      apply Nat.cast_le.mpr
      -- the fiber of `G k` over `β` injects into the fine bins of the cell of `y`
      have hsub : ((G k).filter (fun p => p.2 = β)).image (fun p => p.1) ⊆
          ((PM ∩ QM k).filter (fun x => (fun j : Fin 2 => ⌊x j / r⌋) =
            (fun j : Fin 2 => ⌊embedPt r α₀ β j / r⌋))).image
            (fun x => ⌊(x 1 - r * x 0) / (r * r)⌋) := by
        intro α hα
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hα
        obtain ⟨hpG, hpβ⟩ := mem_filter.mp hp
        obtain ⟨hp1, hp2⟩ := mem_product.mp (hGk hpG)
        refine mem_image.mpr ⟨E p, mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
        · have hEQ : E p ∈ QM k := mem_image.mpr ⟨p, hpG, rfl⟩
          exact mem_inter.mpr ⟨hQM k hk hEQ, hEQ⟩
        · funext j
          fin_cases j
          · simp [E, hpβ]
          · simp only [E]
            show ⌊embedPt r p.1 p.2 1 / r⌋ = ⌊embedPt r α₀ β 1 / r⌋
            rw [row_cell hr p.1 p.2 (hA _ hp1).1 (hA _ hp1).2 (hB _ hp2).1 (hB _ hp2).2,
              row_cell hr α₀ β (hA α₀ hα₀).1 (hA α₀ hα₀).2 (hB β hβB).1 (hB β hβB).2]
        · simp only [E]; exact base_fine hr p.1 p.2
      calc ((G k).filter (fun p => p.2 = β)).card
          = (((G k).filter (fun p => p.2 = β)).image (fun p => p.1)).card := by
            rw [card_image_of_injOn]
            intro p hp p' hp' h
            have h2 : p.2 = p'.2 := by
              rw [(mem_filter.mp hp).2, (mem_filter.mp hp').2]
            exact Prod.ext h h2
        _ ≤ _ := card_le_card hsub
    · intro y hy _
      obtain ⟨β, hβ, rfl⟩ := mem_image.mp (mem_filter.mp hy).1
      exact hν0 _ (by simpa using hβ)


/-- A strip model with tolerance `h'` is a raw model with any tolerance `h ≥ 5h'`. -/
theorem rawModel_of_stripModel {a b g h h' r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hh' : 0 ≤ h') (hh : 5 * h' ≤ h) (hM : StripModel a b g h' r) :
    RawModel a b g h r := by
  classical
  obtain ⟨Y, P, μ, K, v, ω, Q, u, i, hu, hYP, hP, hY, hμ1, hbase, hK, hω1, hμball, hωball,
    hdir, hrich⟩ := hM
  have hpow : ∀ x y : ℝ, y ≤ x → r ^ x ≤ r ^ y := fun x y hxy =>
    Real.rpow_le_rpow_of_exponent_ge hr hr1 hxy
  refine ⟨Y, P, μ, K, v, ω, Q, u, i, ?_, hYP, ?_, hY, hμ1, ?_, ?_, hω1, ?_, ?_, ?_, ?_⟩
  · rw [abs_le]; constructor <;> linarith [hu.1, hu.2]
  · intro x hx
    obtain ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩ := hP x hx
    exact ⟨abs_le.mpr ⟨by linarith, h1⟩, abs_le.mpr ⟨by linarith, h3⟩⟩
  · intro j
    exact (hbase j).trans (hpow _ _ (by linarith))
  · intro k hk
    obtain ⟨hωk, ⟨hv0, hv1⟩, ⟨hvu0, hvu1⟩, hQ⟩ := hK k hk
    refine ⟨hωk, abs_le.mpr ⟨by linarith, hv1⟩, abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
    intro x hx
    obtain ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩ := hQ x hx
    exact ⟨abs_le.mpr ⟨by linarith, h1⟩, abs_le.mpr ⟨by linarith, h3⟩⟩
  · intro z R hR hR1
    have hR0 : 0 ≤ R ^ b := Real.rpow_nonneg (hr.le.trans hR) _
    exact (hμball z R hR hR1).trans
      (mul_le_mul_of_nonneg_right (hpow _ _ (by linarith)) hR0)
  · intro z R hR hR1
    have hR0 : 0 ≤ R ^ g := Real.rpow_nonneg (hr.le.trans hR) _
    exact (hωball z R hR hR1).trans
      (mul_le_mul_of_nonneg_right (hpow _ _ (by linarith)) hR0)
  · intro k hk hωk j
    exact (hdir k hk hωk j).trans (hpow _ _ (by linarith))
  · -- every positive direction is rich, hence so is the average
    have hinner : ∀ k ∈ K, ω k * r ^ h ≤ ω k * ∑ y ∈ Y.filter (fun y => r ^ (-a+h) ≤
        ((((P ∩ Q k).filter (fun x => (fun j : Fin 2 => ⌊x j/r⌋) =
          (fun j : Fin 2 => ⌊y j/r⌋))).image
            (fun x => ⌊(x 1-u*x 0)/(r*r)⌋)).card : ℝ)), μ y := by
      intro k hk
      have hωk0 := (hK k hk).1
      rcases hωk0.lt_or_eq with hpos | hzero
      · apply mul_le_mul_of_nonneg_left _ hωk0
        refine (hpow _ _ (by linarith)).trans ((hrich k hk hpos).trans ?_)
        apply sum_le_sum_of_subset_of_nonneg
        · intro y hy
          obtain ⟨hyY, hyr⟩ := mem_filter.mp hy
          exact mem_filter.mpr ⟨hyY, (hpow _ _ (by linarith)).trans hyr⟩
        · intro y hy _
          exact (hY y (mem_filter.mp hy).1).1
      · rw [← hzero]; simp
    calc r ^ h = ∑ k ∈ K, ω k * r ^ h := by rw [← sum_mul, hω1, one_mul]
      _ ≤ _ := sum_le_sum hinner

/-- Every abstract ABC configuration with tolerance `h/5` at a scale `0 < r ≤ 1/4` is a raw
model with tolerance `h`. -/
theorem rawModel_of_ABCConfig {a b g h r : ℝ} (hr : 0 < r) (hr4 : r ≤ 1/4) (hh : 0 ≤ h)
    (hcfg : ABCConfig a b g (h/5) r) : RawModel a b g h r :=
  rawModel_of_stripModel hr (by linarith) (by positivity) (by linarith)
    (stripModel_of_ABCConfig hr hr4 hcfg)

end Submission.Lib.BR3ABCEmbedding
