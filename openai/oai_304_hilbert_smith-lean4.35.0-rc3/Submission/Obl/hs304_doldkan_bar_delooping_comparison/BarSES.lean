import Mathlib

/-!
# The diagonal bar construction of a simplicial rational vector space

For a simplicial `ℚ`-module `A` we build

* `E A`, the homogeneous bar construction: its `m`-simplices are the `(m+1)`-tuples in `A_m`;
* `D A`, the diagonal bar construction in bar coordinates: its `m`-simplices are the `m`-tuples
  in `A_m` (this is the diagonal of the levelwise nerves of the groups `A_m`);
* the short exact sequence `0 ⟶ A ⟶ E A ⟶ D A ⟶ 0` (constant tuples, consecutive differences);
* an explicit simplicial contraction of `E A` (`homotopyE`), so that its Moore complex is acyclic.

The connecting map of the homology sequence then identifies the Moore homology of `D A` in
degree `k + 1` with that of `A` in degree `k` (`deltaIso`), and the Moore homology of `D A`
vanishes in degree zero.
-/

open CategoryTheory Opposite Simplicial

noncomputable section

namespace Submission.Obl.hs304_doldkan_bar_delooping_comparison

section Sums
variable {M : Type*} [AddCommGroup M]

lemma sum_ite_lt_succ {m : ℕ} (f : Fin m → M) (j : Fin m) :
    (∑ l : Fin m, if l.val < j.val + 1 then f l else 0) =
      (∑ l : Fin m, if l.val < j.val then f l else 0) + f j := by
  have h : f j = ∑ l : Fin m, if l = j then f l else 0 := by simp
  rw [h, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h1 : l = j
  · subst h1; simp
  · have h3 : l.val ≠ j.val := fun h => h1 (Fin.ext h)
    by_cases h2 : l.val < j.val
    · simp [h1, h2, show l.val < j.val + 1 by omega]
    · simp [h1, h2, show ¬ l.val < j.val + 1 by omega]

end Sums

section Lin
variable (M : Type*) [AddCommGroup M] [Module ℚ M]

/-- Consecutive differences. -/
def diffs (m : ℕ) : (Fin (m + 1) → M) →ₗ[ℚ] (Fin m → M) :=
  LinearMap.pi fun j => LinearMap.proj (R := ℚ) (φ := fun _ : Fin (m + 1) => M) j.succ -
    LinearMap.proj (R := ℚ) (φ := fun _ : Fin (m + 1) => M) j.castSucc

/-- Partial sums. -/
def psums (m : ℕ) : (Fin m → M) →ₗ[ℚ] (Fin (m + 1) → M) :=
  LinearMap.pi fun k => ∑ l : Fin m,
    if l.val < k.val then LinearMap.proj (R := ℚ) (φ := fun _ : Fin m => M) l else 0

variable {M}

@[simp] lemma diffs_apply {m : ℕ} (a : Fin (m + 1) → M) (j : Fin m) :
    diffs M m a j = a j.succ - a j.castSucc := rfl

@[simp] lemma psums_apply {m : ℕ} (g : Fin m → M) (k : Fin (m + 1)) :
    psums M m g k = ∑ l : Fin m, if l.val < k.val then g l else 0 := by
  simp [psums, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> simp

lemma diffs_psums {m : ℕ} (g : Fin m → M) : diffs M m (psums M m g) = g := by
  funext j
  simp only [diffs_apply, psums_apply, Fin.val_succ, Fin.val_castSucc]
  rw [sum_ite_lt_succ]
  abel

lemma psums_diffs {m : ℕ} (a : Fin (m + 1) → M) (k : Fin (m + 1)) :
    psums M m (diffs M m a) k = a k - a 0 := by
  induction k using Fin.induction with
  | zero => simp
  | succ i ih =>
    rw [psums_apply] at ih ⊢
    simp only [Fin.val_succ, Fin.val_castSucc] at ih ⊢
    rw [sum_ite_lt_succ, ih, diffs_apply]
    abel

lemma psums_diffs' {m : ℕ} (a : Fin (m + 1) → M) :
    psums M m (diffs M m a) = a - fun _ => a 0 := by
  funext k; rw [psums_diffs]; rfl

lemma diffs_const {m : ℕ} (c : M) : diffs M m (fun _ => c) = 0 := by
  funext j; simp

end Lin

variable (A : SimplicialObject (ModuleCat.{0} ℚ))

/-- Homogeneous bar construction. -/
abbrev E : SimplicialObject (ModuleCat.{0} ℚ) where
  obj Δ := ModuleCat.of ℚ (Fin (Δ.unop.len + 1) → A.obj Δ)
  map {Δ Δ'} f := ModuleCat.ofHom
    (LinearMap.pi fun i => (A.map f).hom ∘ₗ LinearMap.proj (f.unop.toOrderHom i))
  map_id Δ := by
    ext a i
    simp
  map_comp f g := by
    ext a i
    simp

@[simp] lemma E_map_apply {Δ Δ' : SimplexCategoryᵒᵖ} (f : Δ ⟶ Δ')
    (a : Fin (Δ.unop.len + 1) → A.obj Δ) (i : Fin (Δ'.unop.len + 1)) :
    ((E A).map f).hom a i = (A.map f).hom (a (f.unop.toOrderHom i)) := rfl

lemma E_map_const {Δ Δ' : SimplexCategoryᵒᵖ} (f : Δ ⟶ Δ') (c : A.obj Δ) :
    ((E A).map f).hom (fun _ => c) = fun _ => (A.map f).hom c := rfl

/-- Objects of the diagonal bar construction. -/
abbrev Dobj (Δ : SimplexCategoryᵒᵖ) : ModuleCat.{0} ℚ := ModuleCat.of ℚ (Fin Δ.unop.len → A.obj Δ)

/-- Differences, degreewise. -/
def pE (Δ : SimplexCategoryᵒᵖ) : (E A).obj Δ ⟶ Dobj A Δ := ModuleCat.ofHom (diffs _ _)

/-- Partial sums, degreewise. -/
def sE (Δ : SimplexCategoryᵒᵖ) : Dobj A Δ ⟶ (E A).obj Δ := ModuleCat.ofHom (psums _ _)

/-- The constant tuple on the zeroth entry. -/
def cE (Δ : SimplexCategoryᵒᵖ) : (E A).obj Δ ⟶ (E A).obj Δ :=
  ModuleCat.ofHom (LinearMap.pi fun _ => LinearMap.proj (R := ℚ)
    (φ := fun _ : Fin (Δ.unop.len + 1) => A.obj Δ) 0)

lemma sE_pE (Δ : SimplexCategoryᵒᵖ) : sE A Δ ≫ pE A Δ = 𝟙 _ := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro g
  exact diffs_psums (M := A.obj Δ) g

lemma pE_sE (Δ : SimplexCategoryᵒᵖ) : pE A Δ ≫ sE A Δ = 𝟙 _ - cE A Δ := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro a
  funext k
  exact psums_diffs (M := A.obj Δ) a k

lemma cE_pE (Δ : SimplexCategoryᵒᵖ) : cE A Δ ≫ pE A Δ = 0 := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro a
  exact diffs_const (M := A.obj Δ) _

lemma cE_map_pE {Δ Δ' : SimplexCategoryᵒᵖ} (f : Δ ⟶ Δ') :
    cE A Δ ≫ (E A).map f ≫ pE A Δ' = 0 := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro a
  change diffs (A.obj Δ') Δ'.unop.len (fun _ => (A.map f).hom (a 0)) = 0
  exact diffs_const (M := A.obj Δ') _

/-- The diagonal bar construction, in bar coordinates. -/
def D : SimplicialObject (ModuleCat.{0} ℚ) where
  obj Δ := Dobj A Δ
  map {Δ Δ'} f := sE A Δ ≫ (E A).map f ≫ pE A Δ'
  map_id Δ := by
    rw [CategoryTheory.Functor.map_id, Category.id_comp, sE_pE]
  map_comp {Δ Δ' Δ''} f g := by
    rw [Category.assoc, Category.assoc, reassoc_of% pE_sE, Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp,
      cE_map_pE, Limits.comp_zero, sub_zero, Functor.map_comp, Category.assoc]

/-- The inclusion of constant tuples. -/
def ι : A ⟶ E A where
  app Δ := ModuleCat.ofHom (LinearMap.pi fun _ => LinearMap.id)
  naturality Δ Δ' f := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    rfl

/-- Consecutive differences. -/
def p : E A ⟶ D A where
  app Δ := pE A Δ
  naturality Δ Δ' f := by
    change (E A).map f ≫ pE A Δ' = pE A Δ ≫ sE A Δ ≫ (E A).map f ≫ pE A Δ'
    rw [reassoc_of% pE_sE, Preadditive.sub_comp, Category.id_comp, cE_map_pE, sub_zero]

lemma ι_p : ι A ≫ p A = 0 := by
  ext Δ : 2
  apply LinearMap.ext; intro x
  exact diffs_const _


lemma val_succAbove' {n : ℕ} (p : Fin (n + 1)) (i : Fin n) :
    (p.succAbove i).val = if i.val < p.val then i.val else i.val + 1 := by
  unfold Fin.succAbove
  split_ifs with h1 h2 h2 <;> simp_all [Fin.lt_def] <;> omega

lemma val_predAbove' {n : ℕ} (p : Fin n) (i : Fin (n + 1)) :
    (p.predAbove i).val = if p.val < i.val then i.val - 1 else i.val := by
  by_cases h : p.castSucc < i
  · rw [Fin.predAbove_of_castSucc_lt _ _ h, Fin.val_pred, if_pos (by simpa [Fin.lt_def] using h)]
  · rw [Fin.predAbove_of_le_castSucc _ _ (not_lt.mp h), Fin.coe_castPred,
      if_neg (by simpa [Fin.lt_def] using h)]

/-- Fin arithmetic via values. -/
local macro "fin_omega" : tactic => `(tactic| (
  simp only [val_succAbove', val_predAbove', Fin.val_castSucc, Fin.val_succ, Fin.val_last,
    Fin.val_zero, Fin.le_def, Fin.lt_def, Fin.ext_iff, Fin.succAbove_zero] at *
  first | omega | (split_ifs at * <;> omega)))

lemma hom_comp_apply {M N P : ModuleCat.{0} ℚ} (f : M ⟶ N) (g : N ⟶ P) (x : M) :
    g.hom (f.hom x) = (f ≫ g).hom x := rfl

/-- The masked degeneracy used to contract `E A`. -/
def hE {n : ℕ} (i : Fin (n + 1)) : (E A) _⦋n⦌ ⟶ (E A) _⦋n + 1⦌ :=
  ModuleCat.ofHom (LinearMap.pi fun j : Fin (n + 2) =>
    if j.val ≤ i.val then
      (A.σ i).hom ∘ₗ LinearMap.proj (R := ℚ) (φ := fun _ : Fin (n + 1) => A _⦋n⦌) (i.predAbove j)
    else 0)

lemma hE_apply {n : ℕ} (i : Fin (n + 1)) (a : Fin (n + 1) → A _⦋n⦌) (j : Fin (n + 2)) :
    (hE A i).hom a j = if j.val ≤ i.val then (A.σ i).hom (a (i.predAbove j)) else 0 := by
  unfold hE
  rw [ModuleCat.hom_ofHom, LinearMap.pi_apply]
  split_ifs <;> rfl

lemma E_δ_apply {n : ℕ} (i : Fin (n + 2)) (a : Fin (n + 2) → A _⦋n + 1⦌) (k : Fin (n + 1)) :
    ((E A).δ i).hom a k = (A.δ i).hom (a (i.succAbove k)) := rfl

lemma E_σ_apply {n : ℕ} (i : Fin (n + 1)) (a : Fin (n + 1) → A _⦋n⦌) (k : Fin (n + 2)) :
    ((E A).σ i).hom a k = (A.σ i).hom (a (i.predAbove k)) := rfl

/-- The contraction of the homogeneous bar construction. -/
def homotopyE : SimplicialObject.Homotopy (𝟙 (E A)) 0 where
  h i := hE A i
  h_zero_comp_δ_zero n := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro a; funext k
    change (A.δ 0).hom ((hE A 0).hom a ((0 : Fin (n + 2)).succAbove k)) = 0
    rw [hE_apply, if_neg (by rw [Fin.succAbove_zero]; simp), map_zero]
  h_last_comp_δ_last n := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro a; funext k
    change (A.δ (Fin.last (n + 1))).hom ((hE A (Fin.last n)).hom a
      ((Fin.last (n + 1)).succAbove k)) = a k
    rw [hE_apply, if_pos (by fin_omega)]
    have hidx : (Fin.last n).predAbove ((Fin.last (n + 1)).succAbove k) = k := by fin_omega
    rw [hidx, hom_comp_apply, ← Fin.succ_last, A.δ_comp_σ_succ]
    rfl
  h_succ_comp_δ_castSucc_of_lt {n} i j hij := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro a; funext k
    change (A.δ i.castSucc).hom ((hE A j.succ).hom a (i.castSucc.succAbove k)) =
      (hE A j).hom (((E A).δ i).hom a) k
    rw [hE_apply, hE_apply]
    by_cases hk : k.val ≤ j.val
    · rw [if_pos (by fin_omega), if_pos hk, E_δ_apply]
      have hidx : j.succ.predAbove (i.castSucc.succAbove k) = i.succAbove (j.predAbove k) := by
        fin_omega
      rw [hidx, hom_comp_apply, hom_comp_apply, A.δ_comp_σ_of_le hij]
    · rw [if_neg (by fin_omega), if_neg hk, map_zero]
  h_succ_comp_δ_castSucc_succ {n} j := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro a; funext k
    change (A.δ j.castSucc.succ).hom ((hE A j.succ).hom a (j.castSucc.succ.succAbove k)) =
      (A.δ j.castSucc.succ).hom ((hE A j.castSucc).hom a (j.castSucc.succ.succAbove k))
    rw [hE_apply, hE_apply]
    by_cases hk : k.val ≤ j.val
    · rw [if_pos (by fin_omega), if_pos (by fin_omega)]
      have h1 : j.succ.predAbove (j.castSucc.succ.succAbove k) = k := by fin_omega
      have h2 : j.castSucc.predAbove (j.castSucc.succ.succAbove k) = k := by fin_omega
      rw [h1, h2, hom_comp_apply, hom_comp_apply, Fin.succ_castSucc, A.δ_comp_σ_self,
        ← Fin.succ_castSucc, A.δ_comp_σ_succ]
    · rw [if_neg (by fin_omega), if_neg (by fin_omega)]
  h_castSucc_comp_δ_succ_of_lt {n} i j hji := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro a; funext k
    change (A.δ i.succ).hom ((hE A j.castSucc).hom a (i.succ.succAbove k)) =
      (hE A j).hom (((E A).δ i).hom a) k
    rw [hE_apply, hE_apply]
    by_cases hk : k.val ≤ j.val
    · rw [if_pos (by fin_omega), if_pos hk, E_δ_apply]
      have hidx : j.castSucc.predAbove (i.succ.succAbove k) = i.succAbove (j.predAbove k) := by
        fin_omega
      rw [hidx, hom_comp_apply, hom_comp_apply, A.δ_comp_σ_of_gt hji]
    · rw [if_neg (by fin_omega), if_neg hk, map_zero]
  h_comp_σ_castSucc_of_le {n} i j hij := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro a; funext k
    change (A.σ i.castSucc).hom ((hE A j).hom a (i.castSucc.predAbove k)) =
      (hE A j.succ).hom (((E A).σ i).hom a) k
    rw [hE_apply, hE_apply]
    by_cases hk : k.val ≤ j.val + 1
    · rw [if_pos (by fin_omega), if_pos (by fin_omega), E_σ_apply]
      have hidx : j.predAbove (i.castSucc.predAbove k) = i.predAbove (j.succ.predAbove k) := by
        fin_omega
      rw [hidx, hom_comp_apply, hom_comp_apply, A.σ_comp_σ hij]
    · rw [if_neg (by fin_omega), if_neg (by fin_omega), map_zero]
  h_comp_σ_succ_of_lt {n} i j hji := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro a; funext k
    change (A.σ i.succ).hom ((hE A j).hom a (i.succ.predAbove k)) =
      (hE A j.castSucc).hom (((E A).σ i).hom a) k
    rw [hE_apply, hE_apply]
    by_cases hk : k.val ≤ j.val
    · rw [if_pos (by fin_omega), if_pos (by fin_omega), E_σ_apply]
      have hidx : j.predAbove (i.succ.predAbove k) = i.predAbove (j.castSucc.predAbove k) := by
        fin_omega
      rw [hidx, hom_comp_apply, hom_comp_apply, A.σ_comp_σ hji]
    · rw [if_neg (by fin_omega), if_neg (by fin_omega), map_zero]


open AlgebraicTopology

/-- The Moore complex of the homogeneous bar construction is acyclic. -/
lemma isZero_homology_E (i : ℕ) :
    Limits.IsZero (((alternatingFaceMapComplex (ModuleCat.{0} ℚ)).obj (E A)).homology i) := by
  rw [Limits.IsZero.iff_id_eq_zero]
  have h := ((homotopyE A).toChainHomotopy).homologyMap_eq i
  rw [CategoryTheory.Functor.map_id, Functor.map_zero, HomologicalComplex.homologyMap_id,
    HomologicalComplex.homologyMap_zero] at h
  exact h

/-- The short exact sequence of Moore complexes. -/
def sesK : ShortComplex (ChainComplex (ModuleCat.{0} ℚ) ℕ) :=
  ShortComplex.mk ((alternatingFaceMapComplex (ModuleCat.{0} ℚ)).map (ι A))
    ((alternatingFaceMapComplex (ModuleCat.{0} ℚ)).map (p A))
    (by rw [← Functor.map_comp, ι_p, Functor.map_zero])

lemma sesK_shortExact : (sesK A).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro m
  apply ModuleCat.shortComplex_shortExact
  · intro a
    constructor
    · intro ha
      refine ⟨a 0, ?_⟩
      funext k
      have h1 := psums_diffs (M := A _⦋m⦌) a k
      change diffs _ _ a = 0 at ha
      rw [ha, map_zero] at h1
      change a 0 = a k
      exact (sub_eq_zero.mp h1.symm).symm
    · rintro ⟨x, rfl⟩
      exact diffs_const (M := A _⦋m⦌) x
  · intro x y hxy
    exact congrFun hxy 0
  · intro g
    exact ⟨psums _ _ g, diffs_psums (M := A _⦋m⦌) g⟩

/-- The connecting isomorphism: the Moore homology of the diagonal bar construction is that of
`A`, shifted by one. -/
def deltaIso (k : ℕ) :
    ((alternatingFaceMapComplex (ModuleCat.{0} ℚ)).obj (D A)).homology (k + 1) ≅
      ((alternatingFaceMapComplex (ModuleCat.{0} ℚ)).obj A).homology k :=
  (sesK_shortExact A).δIso (k + 1) k (by simp) (isZero_homology_E A _) (isZero_homology_E A _)

lemma isZero_homology_D_zero :
    Limits.IsZero (((alternatingFaceMapComplex (ModuleCat.{0} ℚ)).obj (D A)).homology 0) := by
  apply ShortComplex.isZero_homology_of_isZero_X₂
  change Limits.IsZero (ModuleCat.of ℚ (Fin 0 → A _⦋0⦌))
  apply ModuleCat.isZero_of_subsingleton

end Submission.Obl.hs304_doldkan_bar_delooping_comparison
