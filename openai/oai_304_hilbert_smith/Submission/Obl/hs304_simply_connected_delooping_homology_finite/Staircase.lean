import Submission.Obl.hs304_bicomplex_total_finite_of_e2.Convergence

/-!
# The bottom-row reverse staircase for first-quadrant bicomplexes

Let `K` be a first-quadrant bicomplex over a Noetherian ring. We show that the bottom-row
second-page module `E²_{n+1,0}` (horizontal homology of the vertical `H₀`) is finitely
generated as soon as `H_{n+1}(Tot K)` is finitely generated and so are the second-page
modules `E²_{p,q}` with `p + q = n` and `q ≥ 1`, the targets of the differentials leaving
`E²_{n+1,0}`.

The argument works on the chain level and needs no spectral-sequence object. A total chain
`c` of degree `n + 1` whose boundary lies in the columns `< n + 1 - k` represents, through its
bottom corner, an element of `E²_{n+1,0}` (`edgeClass`); these elements form submodules
`S k`, decreasing in `k`, with `S 1 = ⊤` and `S (n + 1)` the image of `H_{n+1}(Tot K)`. The
leading second-page class of `d c` (from o097's `Convergence.lean`) is a linear map to
`E²_{n-k,k}` whose kernel consists of chains that can be corrected, by a correction chain
away from the bottom corner, into the next stage. So every `S k / S (k + 1)` is finitely
generated and the finite filtration gives the result.
-/

namespace Submission.Obl.hs304_simply_connected_delooping_homology_finite.Staircase

open CategoryTheory Limits
open Submission.Lib.HS304BicomplexChains
open Submission.Obl.hs304_bicomplex_total_finite_of_e2.Convergence

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

variable {R : Type} [CommRing R]

lemma next_down (n : ℕ) : (ComplexShape.down ℕ).next (n + 1) = n := by simp

lemma bottom_cycle_condition (K : ChainComplex (ModuleCat.{0} R) ℕ) (x : K.X 0) :
    x ∈ Cycle K 0 := by
  change (K.d 0 ((ComplexShape.down ℕ).next 0)).hom x = 0
  rw [K.shape 0 ((ComplexShape.down ℕ).next 0) (by simp)]
  rfl

/-- Every element in vertical degree zero is a vertical cycle. -/
def bottomCycle (K : ChainComplex (ModuleCat.{0} R) ℕ) : K.X 0 →ₗ[R] Cycle K 0 :=
  LinearMap.codRestrict _ LinearMap.id (fun x => bottom_cycle_condition K x)

/-- The vertical `H₀` class of an element in vertical degree zero. -/
def bottomClass (K : ChainComplex (ModuleCat.{0} R) ℕ) : K.X 0 →ₗ[R] K.homology 0 :=
  (cycleClass K 0).comp (bottomCycle K)

lemma bottomClass_apply (K : ChainComplex (ModuleCat.{0} R) ℕ) (x : K.X 0) :
    bottomClass K x = cycleClass K 0 ⟨x, bottom_cycle_condition K x⟩ := rfl

lemma bottomClass_naturality {K L : ChainComplex (ModuleCat.{0} R) ℕ} (f : K ⟶ L)
    (x : K.X 0) :
    (HomologicalComplex.homologyMap f 0).hom (bottomClass K x) =
      bottomClass L ((f.f 0).hom x) := by
  rw [bottomClass_apply, homologyMap_cycleClass, bottomClass_apply]
  congr 1
  exact Subtype.ext (mapCycles_val f 0 _)

lemma bottomClass_boundary (K : ChainComplex (ModuleCat.{0} R) ℕ) (b : K.X 1) :
    bottomClass K ((K.d 1 0).hom b) = 0 := by
  rw [bottomClass_apply]
  exact (cycleClass_eq_zero_iff K 0 _).mpr ⟨b, rfl⟩

lemma bottomClass_eq_zero_iff (K : ChainComplex (ModuleCat.{0} R) ℕ) (x : K.X 0) :
    bottomClass K x = 0 ↔ ∃ b : K.X 1, (K.d 1 0).hom b = x := by
  rw [bottomClass_apply]
  exact cycleClass_eq_zero_iff K 0 _

lemma bottomClass_surjective (K : ChainComplex (ModuleCat.{0} R) ℕ) :
    Function.Surjective (bottomClass K) := by
  intro y
  obtain ⟨z, rfl⟩ := cycleClass_surjective K 0 y
  exact ⟨z.val, by rw [bottomClass_apply]⟩

variable (K : Bicomplex (R := R))

/-- Total chains of degree `n + 1` whose boundary lies in the columns `< n + 1 - k`. -/
def W (n k : ℕ) : Submodule R ((total K).X (n + 1)) :=
  (columnBound K n (n + 1 - k)).comap ((total K).d (n + 1) n).hom

lemma mem_W (n k : ℕ) (c : (total K).X (n + 1)) :
    c ∈ W K n k ↔ ((total K).d (n + 1) n).hom c ∈ columnBound K n (n + 1 - k) := Iff.rfl

lemma W_anti (n : ℕ) {k l : ℕ} (hkl : k ≤ l) : W K n l ≤ W K n k := by
  intro c hc
  exact columnBound_mono K n (by omega) hc

/-- The bottom corner of a chain in `W K n 1` is a horizontal cycle of the vertical `H₀` row. -/
lemma edge_cycle_condition (n : ℕ) (c : W K n 1) :
    bottomClass (K.X (n + 1)) (coordinate K (n + 1) (n + 1) 0 c.val) ∈
      Cycle (columnHomology K 0) (n + 1) := by
  change ((columnHomology K 0).d (n + 1) ((ComplexShape.down ℕ).next (n + 1))).hom _ = 0
  rw [next_down]
  change (HomologicalComplex.homologyMap (K.d (n + 1) n) 0).hom _ = 0
  rw [bottomClass_naturality, bottomClass_eq_zero_iff]
  have hc := c.property n 0 (by omega)
  rw [coordinate_d K n n 0 (by omega)] at hc
  refine ⟨-(((-1 : ℤˣ) ^ n) • coordinate K (n + 1) n (0 + 1) c.val), ?_⟩
  rw [map_neg, Units.smul_def, map_zsmul, ← Units.smul_def]
  rw [eq_comm, ← sub_eq_zero, sub_neg_eq_add]
  exact hc

/-- The horizontal cycle given by the bottom corner. -/
def edgeCycle (n : ℕ) : W K n 1 →ₗ[R] Cycle (columnHomology K 0) (n + 1) :=
  LinearMap.codRestrict _
    ((bottomClass (K.X (n + 1))).comp
      ((coordinate K (n + 1) (n + 1) 0).comp (W K n 1).subtype))
    (fun c => edge_cycle_condition K n c)

/-- The class in `E²_{n+1,0}` of the bottom corner. -/
def edgeClass (n : ℕ) : W K n 1 →ₗ[R] secondPage K (n + 1) 0 :=
  (cycleClass (columnHomology K 0) (n + 1)).comp (edgeCycle K n)

lemma edgeClass_apply (n : ℕ) (c : W K n 1) :
    edgeClass K n c = cycleClass (columnHomology K 0) (n + 1)
      ⟨bottomClass (K.X (n + 1)) (coordinate K (n + 1) (n + 1) 0 c.val),
        edge_cycle_condition K n c⟩ := rfl

lemma edgeClass_eq_of_coordinate_eq (n : ℕ) (c c' : W K n 1)
    (h : coordinate K (n + 1) (n + 1) 0 c.val = coordinate K (n + 1) (n + 1) 0 c'.val) :
    edgeClass K n c = edgeClass K n c' := by
  rw [edgeClass_apply, edgeClass_apply]
  congr 1
  exact Subtype.ext (congrArg (bottomClass (K.X (n + 1))) h)

/-- Every element of `E²_{n+1,0}` is the class of the bottom corner of a chain in `W K n 1`. -/
lemma edgeClass_surjective (n : ℕ) : Function.Surjective (edgeClass K n) := by
  intro e
  obtain ⟨y, rfl⟩ := cycleClass_surjective (columnHomology K 0) (n + 1) e
  obtain ⟨x, hx⟩ := bottomClass_surjective (K.X (n + 1)) y.val
  have hy := cycle_condition (columnHomology K 0) (n + 1) y
  change (HomologicalComplex.homologyMap (K.d (n + 1) n) 0).hom y.val = 0 at hy
  rw [← hx, bottomClass_naturality, bottomClass_eq_zero_iff] at hy
  obtain ⟨w, hw⟩ := hy
  let c : (total K).X (n + 1) :=
    (K.ιTotal (ComplexShape.down ℕ) (n + 1) 0 (n + 1) (by dsimp [ComplexShape.π])).hom x -
      (K.ιTotal (ComplexShape.down ℕ) n 1 (n + 1)
        (by dsimp [ComplexShape.π])).hom (((-1 : ℤˣ) ^ n) • w)
  have hc : c ∈ W K n 1 := by
    intro p q hp
    by_cases hpq : p + q = n
    · have hp' : p = n := by omega
      have hq' : q = 0 := by omega
      subst hp' hq'
      rw [coordinate_d K p p 0 (by omega)]
      simp (disch := omega) only [c, map_sub, coordinate_inclusion, coordinate_inclusion_ne,
        sub_zero, zero_sub]
      rw [map_neg, smul_neg, unit_smul_linear_cancel]
      rw [show ((K.X p).d (0 + 1) 0).hom w = ((K.d (p + 1) p).f 0).hom x from hw,
        add_neg_cancel]
    · rw [coordinate_eq_zero_of_degree K n p q hpq]
      rfl
  refine ⟨⟨c, hc⟩, ?_⟩
  rw [edgeClass_apply]
  congr 1
  apply Subtype.ext
  change bottomClass (K.X (n + 1)) (coordinate K (n + 1) (n + 1) 0 c) = y.val
  simp (disch := omega) only [c, map_sub, coordinate_inclusion, coordinate_inclusion_ne,
    sub_zero]
  exact hx

/-- The bottom-corner class of a total boundary vanishes. -/
lemma edgeClass_boundary (n : ℕ) (b : (total K).X (n + 2)) (hb : ((total K).d (n + 2) (n + 1)).hom b ∈ W K n 1) :
    edgeClass K n ⟨_, hb⟩ = 0 := by
  rw [edgeClass_apply]
  apply (cycleClass_eq_zero_iff (columnHomology K 0) (n + 1) _).mpr
  refine ⟨bottomClass (K.X (n + 2)) (coordinate K (n + 2) (n + 2) 0 b), ?_⟩
  change (HomologicalComplex.homologyMap (K.d (n + 2) (n + 1)) 0).hom _ = _
  rw [bottomClass_naturality]
  change _ = bottomClass (K.X (n + 1))
    (coordinate K (n + 1) (n + 1) 0 (((total K).d (n + 1 + 1) (n + 1)).hom b))
  rw [coordinate_d K (n + 1) (n + 1) 0 (by omega), map_add, Units.smul_def, map_zsmul,
    bottomClass_boundary, smul_zero, add_zero]

/-- The stage `k` of the bottom-row filtration of `E²_{n+1,0}`. -/
def S (n k : ℕ) : Submodule R (secondPage K (n + 1) 0) :=
  ((W K n k).comap (W K n 1).subtype).map (edgeClass K n)

lemma S_one (n : ℕ) : S K n 1 = ⊤ := by
  apply top_unique
  intro e _
  obtain ⟨c, rfl⟩ := edgeClass_surjective K n e
  exact ⟨c, c.property, rfl⟩

lemma S_anti (n : ℕ) {k l : ℕ} (hkl : k ≤ l) : S K n l ≤ S K n k :=
  Submodule.map_mono (Submodule.comap_mono (W_anti K n hkl))

/-- The last stage is the image of `H_{n+1}(Tot K)`, hence finitely generated. -/
lemma S_top_finite [IsNoetherianRing R] (n : ℕ)
    [Module.Finite R ((total K).homology (n + 1))] :
    Module.Finite R (S K n (n + 1)) := by
  have hcyc : ∀ z : W K n (n + 1), z.val ∈ Cycle (total K) (n + 1) := by
    intro z
    change ((total K).d (n + 1) ((ComplexShape.down ℕ).next (n + 1))).hom z.val = 0
    rw [next_down]
    have hz := z.property
    rw [mem_W, show n + 1 - (n + 1) = 0 by omega, columnBound_zero] at hz
    exact hz
  let toCycle : W K n (n + 1) →ₗ[R] Cycle (total K) (n + 1) :=
    LinearMap.codRestrict _ (W K n (n + 1)).subtype hcyc
  let c : W K n (n + 1) →ₗ[R] (total K).homology (n + 1) :=
    (cycleClass (total K) (n + 1)).comp toCycle
  let incl : W K n (n + 1) →ₗ[R] W K n 1 := Submodule.inclusion (W_anti K n (by omega))
  let a : W K n (n + 1) →ₗ[R] S K n (n + 1) :=
    LinearMap.codRestrict _ ((edgeClass K n).comp incl) (fun z => ⟨incl z, z.property, rfl⟩)
  refine finite_of_ker_le c a ?_ ?_
  · rintro ⟨e, ⟨z, hz, rfl⟩⟩
    exact ⟨⟨z.val, hz⟩, Subtype.ext rfl⟩
  · intro z hz
    rw [LinearMap.mem_ker] at hz ⊢
    obtain ⟨b, hb⟩ := (cycleClass_eq_zero_iff (total K) (n + 1) (toCycle z)).mp hz
    apply Subtype.ext
    change edgeClass K n (incl z) = 0
    have hb1 : ((total K).d (n + 2) (n + 1)).hom b ∈ W K n 1 := by
      rw [hb]
      exact (incl z).property
    have heq : incl z = ⟨_, hb1⟩ := Subtype.ext hb.symm
    rw [heq]
    exact edgeClass_boundary K n b hb1

/-- One step of the staircase: `S k / S (k + 1)` is finitely generated when `E²_{p,k}` is,
where `n = p + k`. -/
lemma S_step_finite [IsNoetherianRing R] (p q : ℕ) (hq : 1 ≤ q)
    [Module.Finite R (secondPage K p q)] :
    Module.Finite R (S K (p + q) q ⧸ (S K (p + q) (q + 1)).comap (S K (p + q) q).subtype) := by
  have hfilt : ∀ z : W K (p + q) q,
      ((total K).d (p + q + 1) (p + q)).hom z.val ∈ FilteredCycles K (p + q) (p + 1) := by
    intro z
    refine ⟨?_, ?_⟩
    · have hz := z.property
      rw [mem_W, show p + q + 1 - q = p + 1 by omega] at hz
      exact hz
    · change ((total K).d (p + q) ((ComplexShape.down ℕ).next (p + q))).hom
        (((total K).d (p + q + 1) (p + q)).hom z.val) = 0
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.d_comp_d]
      rfl
  let toFiltered : W K (p + q) q →ₗ[R] FilteredCycles K (p + q) (p + 1) :=
    LinearMap.codRestrict _ (((total K).d (p + q + 1) (p + q)).hom.comp (W K (p + q) q).subtype)
      hfilt
  let φ : W K (p + q) q →ₗ[R] secondPage K p q := (leadingSecondClass K p q).comp toFiltered
  let incl : W K (p + q) q →ₗ[R] W K (p + q) 1 := Submodule.inclusion (W_anti K (p + q) hq)
  let a₀ : W K (p + q) q →ₗ[R] S K (p + q) q :=
    LinearMap.codRestrict _ ((edgeClass K (p + q)).comp incl)
      (fun z => ⟨incl z, z.property, rfl⟩)
  let a := ((S K (p + q) (q + 1)).comap (S K (p + q) q).subtype).mkQ.comp a₀
  refine finite_of_ker_le φ a ?_ ?_
  · intro e
    obtain ⟨e, rfl⟩ := Submodule.mkQ_surjective _ e
    obtain ⟨e, ⟨z, hz, rfl⟩⟩ := e
    exact ⟨⟨z.val, hz⟩, rfl⟩
  · intro z hz
    rw [LinearMap.mem_ker] at hz ⊢
    obtain ⟨w, v, hv⟩ := leadingSecond_zero_decomposition K p q (toFiltered z) hz
    let b := correctionChain K p q w v
    have hz' : z.val - b ∈ W K (p + q) (q + 1) := by
      rw [mem_W, show p + q + 1 - (q + 1) = p by omega]
      intro i j hi
      rw [map_sub, map_sub]
      by_cases hip : i = p
      · subst i
        by_cases hjq : j = q
        · subst j
          rw [correction_boundary_leading]
          change coordinate K (p + q) p q (toFiltered z).val - _ = 0
          rw [hv, sub_self]
        · rw [coordinate_eq_zero_of_degree K (p + q) p j (by omega)]
          simp
      · have hi' : p + 1 ≤ i := by omega
        rw [(hfilt z).1 i j hi', correction_boundary_bound K p q w v i j hi', sub_self]
    have hb1 : b ∈ W K (p + q) 1 := by
      have h1 : z.val ∈ W K (p + q) 1 := W_anti K (p + q) hq z.property
      have h2 := W_anti K (p + q) (show 1 ≤ q + 1 by omega) hz'
      have := Submodule.sub_mem _ h1 h2
      rwa [sub_sub_cancel] at this
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    change edgeClass K (p + q) (incl z) ∈ S K (p + q) (q + 1)
    have hedge : edgeClass K (p + q) (incl z) =
        edgeClass K (p + q) ⟨z.val - b, W_anti K (p + q) (by omega) hz'⟩ := by
      apply edgeClass_eq_of_coordinate_eq
      change coordinate K (p + q + 1) (p + q + 1) 0 z.val =
        coordinate K (p + q + 1) (p + q + 1) 0 (z.val - b)
      rw [map_sub]
      simp (disch := omega) only [b, correctionChain, map_add, coordinate_inclusion_ne, add_zero,
        sub_zero]
    rw [hedge]
    exact ⟨⟨z.val - b, W_anti K (p + q) (by omega) hz'⟩, hz', rfl⟩

/-- **Bottom-row reverse staircase.** Finite generation of `H_{n+1}(Tot K)` and of the
second-page modules `E²_{p,q}`, `p + q = n`, `q ≥ 1`, implies finite generation of
`E²_{n+1,0}`. -/
theorem secondPage_bottom_finite [IsNoetherianRing R] (n : ℕ)
    (hT : Module.Finite R ((total K).homology (n + 1)))
    (hE : ∀ p q : ℕ, p + q = n → 1 ≤ q → Module.Finite R (secondPage K p q)) :
    Module.Finite R (secondPage K (n + 1) 0) := by
  have hstage : ∀ j : ℕ, j ≤ n → Module.Finite R (S K n (n + 1 - j)) := by
    intro j
    induction j with
    | zero =>
        intro _
        rw [Nat.sub_zero]
        exact S_top_finite K n
    | succ j ih =>
        intro hj
        have hprev := ih (by omega)
        have hk1 : 1 ≤ n - j := by omega
        have hk : n + 1 - (j + 1) = n - j := by omega
        have hk' : n + 1 - j = n - j + 1 := by omega
        rw [hk]
        rw [hk'] at hprev
        have hp : n = j + (n - j) := by omega
        generalize n - j = k at hprev hp hk1 ⊢
        subst hp
        have := hE j k rfl hk1
        have hq := S_step_finite K j k hk1
        let N := (S K (j + k) (k + 1)).comap (S K (j + k) k).subtype
        have : Module.Finite R N := Module.Finite.equiv
          (Submodule.comapSubtypeEquivOfLe (S_anti K (j + k) (show k ≤ k + 1 by omega))).symm
        exact Module.Finite.of_submodule_quotient N
  have h1 := hstage n le_rfl
  rw [show n + 1 - n = 1 by omega, S_one] at h1
  exact Module.Finite.of_surjective (⊤ : Submodule R (secondPage K (n + 1) 0)).subtype
    (fun x => ⟨⟨x, Submodule.mem_top⟩, rfl⟩)

/-- The class in `E²_{0,0}` of a total chain of degree zero. -/
def edgeClassZero : (total K).X 0 →ₗ[R] secondPage K 0 0 :=
  (cycleClass (columnHomology K 0) 0).comp
    (LinearMap.codRestrict _ ((bottomClass (K.X 0)).comp (coordinate K 0 0 0))
      (fun _ => bottom_cycle_condition (columnHomology K 0) _))

lemma edgeClassZero_apply (c : (total K).X 0) :
    edgeClassZero K c = cycleClass (columnHomology K 0) 0
      ⟨bottomClass (K.X 0) (coordinate K 0 0 0 c), bottom_cycle_condition _ _⟩ := rfl

lemma edgeClassZero_surjective : Function.Surjective (edgeClassZero K) := by
  intro e
  obtain ⟨y, rfl⟩ := cycleClass_surjective (columnHomology K 0) 0 e
  obtain ⟨x, hx⟩ := bottomClass_surjective (K.X 0) y.val
  refine ⟨(K.ιTotal (ComplexShape.down ℕ) 0 0 0 (by dsimp [ComplexShape.π])).hom x, ?_⟩
  rw [edgeClassZero_apply]
  congr 1
  apply Subtype.ext
  change bottomClass (K.X 0) (coordinate K 0 0 0 _) = y.val
  rw [coordinate_inclusion]
  exact hx

lemma edgeClassZero_boundary (b : (total K).X 1) :
    edgeClassZero K (((total K).d 1 0).hom b) = 0 := by
  rw [edgeClassZero_apply]
  apply (cycleClass_eq_zero_iff (columnHomology K 0) 0 _).mpr
  refine ⟨bottomClass (K.X 1) (coordinate K 1 1 0 b), ?_⟩
  change (HomologicalComplex.homologyMap (K.d 1 0) 0).hom _ = _
  rw [bottomClass_naturality]
  change _ = bottomClass (K.X 0)
    (coordinate K 0 0 0 (((total K).d (0 + 1) 0).hom b))
  rw [coordinate_d K 0 0 0 (by omega), map_add, Units.smul_def, map_zsmul,
    bottomClass_boundary, smul_zero, add_zero]

/-- In degree zero the bottom corner is a quotient of `H₀(Tot K)`. -/
theorem secondPage_zero_finite [IsNoetherianRing R]
    (hT : Module.Finite R ((total K).homology 0)) :
    Module.Finite R (secondPage K 0 0) := by
  let toCycle : (total K).X 0 →ₗ[R] Cycle (total K) 0 :=
    LinearMap.codRestrict _ LinearMap.id (fun c => bottom_cycle_condition (total K) c)
  refine finite_of_ker_le ((cycleClass (total K) 0).comp toCycle) (edgeClassZero K)
    (edgeClassZero_surjective K) ?_
  intro z hz
  rw [LinearMap.mem_ker] at hz ⊢
  obtain ⟨b, hb⟩ := (cycleClass_eq_zero_iff (total K) 0 (toCycle z)).mp hz
  change ((total K).d (0 + 1) 0).hom b = z at hb
  rw [← hb]
  exact edgeClassZero_boundary K b

/-- **Bottom-row finiteness from the total complex.** Over a Noetherian ring, finite
generation of `H_n(Tot K)` and of every second-page module `E²_{a,q}` with `a < n` implies
finite generation of `E²_{n,0}`. -/
theorem bottom_finite_of_total [IsNoetherianRing R] (n : ℕ)
    (hT : Module.Finite R ((total K).homology n))
    (hE : ∀ a q : ℕ, a < n → Module.Finite R (secondPage K a q)) :
    Module.Finite R (secondPage K n 0) := by
  cases n with
  | zero => exact secondPage_zero_finite K hT
  | succ n =>
      exact secondPage_bottom_finite K n hT (fun p q hpq _ => hE p q (by omega))

end

end Submission.Obl.hs304_simply_connected_delooping_homology_finite.Staircase

/-- Integral specialization of the reverse staircase, used in the delooping induction. -/
theorem Submission.Obl.hs304_simply_connected_delooping_homology_finite.bicomplex_bottom_finite_of_total :
    ∀ D : HomologicalComplex₂ (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) (ComplexShape.down ℕ),
      ∀ n : ℕ, Module.Finite ℤ ((HomologicalComplex₂.total D (ComplexShape.down ℕ)).homology n) →
      (∀ a q : ℕ, a < n → Module.Finite ℤ
        ((((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) q).mapHomologicalComplex
          (ComplexShape.down ℕ)).obj D).homology a)) →
      Module.Finite ℤ
        ((((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) 0).mapHomologicalComplex
          (ComplexShape.down ℕ)).obj D).homology n) :=
  fun D n hT hE =>
    Submission.Obl.hs304_simply_connected_delooping_homology_finite.Staircase.bottom_finite_of_total
      D n hT hE
