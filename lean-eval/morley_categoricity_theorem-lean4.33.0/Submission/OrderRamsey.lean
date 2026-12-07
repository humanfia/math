import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fin.Tuple.Basic

open Filter

namespace Submission.ModelTheory.Sparse

universe u
variable {α : Type u}

theorem map_bind {α β γ : Type u}
    (U : Ultrafilter α) (F : α → Ultrafilter β) (g : β → γ) :
    (U >>= F).map g = U >>= fun x => (F x).map g := by
  change ((g <$> (U >>= F)) : Ultrafilter γ) = U >>= fun x => g <$> F x
  rw [map_eq_pure_bind, LawfulMonad.bind_assoc]
  rfl

theorem map_const {α β : Type u} (U : Ultrafilter α) (b : β) :
    U.map (fun _ => b) = pure b := by
  ext s
  rw [Ultrafilter.mem_map]
  change (fun _ : α => b) ⁻¹' s ∈ U ↔ b ∈ s
  by_cases hb : b ∈ s
  · rw [Set.preimage_const_of_mem hb]
    exact iff_of_true Filter.univ_mem hb
  · rw [Set.preimage_const_of_notMem hb]
    exact iff_of_false (fun h => U.neBot'.ne (Filter.empty_mem_iff_bot.mp h)) hb


theorem bind_const {α β : Type u} (U : Ultrafilter α) (V : Ultrafilter β) :
    (U >>= fun _ => V) = V := by
  ext s
  change s ∈ Filter.bind (U : Filter α) (fun _ => (↑V : Filter β)) ↔ s ∈ V
  rw [Filter.mem_bind']
  change ({x : α | s ∈ V} ∈ U ↔ s ∈ V)
  by_cases hs : s ∈ V
  · have hset : {x : α | s ∈ V} = Set.univ := Set.eq_univ_of_forall fun _ => hs
    rw [hset]
    exact iff_of_true Filter.univ_mem hs
  · have hset : {x : α | s ∈ V} = ∅ := by ext x; simp [hs]
    rw [hset]
    exact iff_of_false (fun h => U.neBot'.ne (Filter.empty_mem_iff_bot.mp h)) hs


def fubiniPower (U : Ultrafilter α) : (n : ℕ) → Ultrafilter (Fin n → α)
  | 0 => pure default
  | n + 1 => U >>= fun x => (fubiniPower U n).map (Fin.cons x)

@[simp] theorem fubiniPower_zero (U : Ultrafilter α) : fubiniPower U 0 = pure default := rfl
@[simp] theorem fubiniPower_succ (U : Ultrafilter α) (n : ℕ) :
    fubiniPower U (n + 1) = U >>= fun x => (fubiniPower U n).map (Fin.cons x) := rfl

theorem map_projection (U : Ultrafilter α) : ∀ {m n : ℕ} (f : Fin n → Fin m),
    StrictMono f →
      (fubiniPower U m).map (fun xs => xs ∘ f) = fubiniPower U n := by
  intro m
  induction m with
  | zero =>
      intro n f hf
      cases n with
      | zero =>
          rw [fubiniPower_zero, Ultrafilter.map_pure]
          apply congrArg pure
          funext i
          exact Fin.elim0 i
      | succ n => exact Fin.elim0 (f 0)
  | succ m ih =>
      intro n f hf
      cases n with
      | zero =>
          have hfunction : (fun xs : Fin (m + 1) → α => xs ∘ f) = fun _ => default := by
            funext xs i
            exact Fin.elim0 i
          rw [hfunction, map_const]
          exact fubiniPower_zero U
      | succ n =>
          by_cases hzero : f 0 = 0
          · let f' : Fin n → Fin m := fun i =>
              (f i.succ).pred (by
                intro h
                have hlt := hf (Fin.succ_pos i)
                rw [hzero, h] at hlt
                exact (lt_self_iff_false 0).mp hlt)
            have hf' : StrictMono f' := by
              intro i j hij
              apply Fin.succ_lt_succ_iff.mp
              rw [Fin.succ_pred, Fin.succ_pred]
              exact hf (Fin.succ_lt_succ_iff.mpr hij)
            have hprojection (x : α) (xs : Fin m → α) :
                (Fin.cons x xs) ∘ f = Fin.cons x (xs ∘ f') := by
              funext i
              refine Fin.cases ?_ (fun j => ?_) i
              · simp [hzero]
              · simp only [Function.comp_apply]
                rw [show f j.succ = (f' j).succ from (Fin.succ_pred _ _).symm]
                exact (@Fin.cons_succ n (fun _ : Fin (n + 1) => α) x (xs ∘ f') j).symm
            rw [fubiniPower_succ, map_bind]
            congr 1
            funext x
            calc
              ((fubiniPower U m).map (Fin.cons x)).map (fun xs => xs ∘ f) =
                  (fubiniPower U m).map (fun xs => Fin.cons x (xs ∘ f')) := by
                    rw [Ultrafilter.map_map]
                    congr 1
                    funext xs
                    exact hprojection x xs
              _ = ((fubiniPower U m).map (fun xs => xs ∘ f')).map (Fin.cons x) := by
                    rw [Ultrafilter.map_map]
                    apply congrArg (fun g => (fubiniPower U m).map g)
                    funext xs i
                    rfl
              _ = (fubiniPower U n).map (Fin.cons x) := by rw [ih f' hf']
          · let f' : Fin (n + 1) → Fin m := fun i =>
              (f i).pred (by
                intro h
                have hle : f 0 ≤ f i := hf.monotone (Fin.zero_le i)
                rw [h] at hle
                exact hzero (le_antisymm hle (Fin.zero_le _)))
            have hf' : StrictMono f' := by
              intro i j hij
              apply Fin.succ_lt_succ_iff.mp
              rw [Fin.succ_pred, Fin.succ_pred]
              exact hf hij
            have hprojection (x : α) (xs : Fin m → α) :
                (Fin.cons x xs) ∘ f = xs ∘ f' := by
              funext i
              simp only [Function.comp_apply]
              rw [show f i = (f' i).succ from (Fin.succ_pred _ _).symm]
              rfl
            rw [fubiniPower_succ, map_bind]
            have hinner (x : α) :
                ((fubiniPower U m).map (Fin.cons x)).map (fun xs => xs ∘ f) =
                  fubiniPower U (n + 1) := by
              calc
                ((fubiniPower U m).map (Fin.cons x)).map (fun xs => xs ∘ f) =
                    (fubiniPower U m).map (fun xs => xs ∘ f') := by
                      rw [Ultrafilter.map_map]
                      congr 1
                      funext xs
                      exact hprojection x xs
                _ = fubiniPower U (n + 1) := ih f' hf'
            simp_rw [hinner]
            exact bind_const U (fubiniPower U (n + 1))



def SameOrderType {I : Type u} [LT I] {n : ℕ} (a b : Fin n → I) : Prop :=
  ∀ i j, (a i < a j ↔ b i < b j) ∧ (a i = a j ↔ b i = b j)

theorem SameOrderType.refl {I : Type u} [LT I] {n : ℕ} (a : Fin n → I) :
    SameOrderType a a := by
  intro i j
  exact ⟨Iff.rfl, Iff.rfl⟩

theorem SameOrderType.symm {I : Type u} [LT I] {n : ℕ} {a b : Fin n → I}
    (h : SameOrderType a b) : SameOrderType b a := by
  intro i j
  exact ⟨(h i j).1.symm, (h i j).2.symm⟩

theorem SameOrderType.trans {I : Type u} [LT I] {n : ℕ} {a b c : Fin n → I}
    (hab : SameOrderType a b) (hbc : SameOrderType b c) : SameOrderType a c := by
  intro i j
  exact ⟨(hab i j).1.trans (hbc i j).1, (hab i j).2.trans (hbc i j).2⟩

noncomputable def rangeMap {I : Type u} [LT I] {n : ℕ} {a b : Fin n → I}
    (_h : SameOrderType a b) : Set.range a → Set.range b := fun x =>
  ⟨b (Classical.choose x.property), ⟨Classical.choose x.property, rfl⟩⟩

theorem rangeMap_apply {I : Type u} [LT I] {n : ℕ} {a b : Fin n → I}
    (h : SameOrderType a b) (i : Fin n) :
    rangeMap h ⟨a i, ⟨i, rfl⟩⟩ = ⟨b i, ⟨i, rfl⟩⟩ := by
  apply Subtype.ext
  change b (Classical.choose (show a i ∈ Set.range a from ⟨i, rfl⟩)) = b i
  apply (h _ i).2.mp
  exact (Classical.choose_spec (show a i ∈ Set.range a from ⟨i, rfl⟩))

noncomputable def rangeOrderIso {I : Type u} [LinearOrder I] {n : ℕ} {a b : Fin n → I}
    (h : SameOrderType a b) : Set.range a ≃o Set.range b := by
  let forward : Set.range a → Set.range b := rangeMap h
  have hinjective : Function.Injective forward := by
    intro x y hxy
    apply Subtype.ext
    let i := Classical.choose x.property
    let j := Classical.choose y.property
    have hxi : a i = x := Classical.choose_spec x.property
    have hyj : a j = y := Classical.choose_spec y.property
    have hbij : b i = b j := congrArg Subtype.val hxy
    exact hxi.symm.trans (((h i j).2.mpr hbij).trans hyj)
  have hsurjective : Function.Surjective forward := by
    intro y
    let j := Classical.choose y.property
    have hj : b j = y := Classical.choose_spec y.property
    refine ⟨⟨a j, ⟨j, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    exact congrArg Subtype.val (rangeMap_apply h j) |>.trans hj
  let equivalence := Equiv.ofBijective forward ⟨hinjective, hsurjective⟩
  exact RelIso.mk equivalence (by
    intro x y
    let i := Classical.choose x.property
    let j := Classical.choose y.property
    have hxi : a i = x := Classical.choose_spec x.property
    have hyj : a j = y := Classical.choose_spec y.property
    change b i ≤ b j ↔ x.1 ≤ y.1
    rw [← hxi, ← hyj, le_iff_lt_or_eq, le_iff_lt_or_eq, (h i j).1, (h i j).2])

theorem rangeOrderIso_apply {I : Type u} [LinearOrder I] {n : ℕ} {a b : Fin n → I}
    (h : SameOrderType a b) (x : Set.range a) : rangeOrderIso h x = rangeMap h x := by
  rfl

structure OrderFactorization {I : Type u} [LinearOrder I] {n : ℕ} (a b : Fin n → I) where
  k : ℕ
  pattern : Fin n → Fin k
  left : Fin k → I
  right : Fin k → I
  left_strictMono : StrictMono left
  right_strictMono : StrictMono right
  left_factor : left ∘ pattern = a
  right_factor : right ∘ pattern = b

noncomputable def orderFactorization {I : Type u} [LinearOrder I] {n : ℕ}
    {a b : Fin n → I} (h : SameOrderType a b) : OrderFactorization a b := by
  classical
  let s : Finset I := Finset.univ.image a
  let t : Finset I := Finset.univ.image b
  let e : Set.range a ≃o Set.range b := rangeOrderIso h
  have hs : (s : Set I) = Set.range a := by ext x; simp [s]
  have ht : (t : Set I) = Set.range b := by ext x; simp [t]
  have hst : s.card = t.card := by
    let setEquiv : s ≃ t :=
      (Equiv.setCongr hs).trans (e.toEquiv.trans (Equiv.setCongr ht.symm))
    exact (Fintype.card_coe s).symm.trans
      ((Fintype.card_congr setEquiv).trans (Fintype.card_coe t))
  let leftEmbedding := s.orderEmbOfFin rfl
  let rightEmbedding := t.orderEmbOfFin hst.symm
  let pattern : Fin n → Fin s.card := fun i =>
    (s.orderIsoOfFin rfl).symm ⟨a i, by simp [s]⟩
  have hleftFactor : (leftEmbedding : Fin s.card → I) ∘ pattern = a := by
    funext i
    exact congrArg Subtype.val
      ((s.orderIsoOfFin rfl).apply_symm_apply ⟨a i, by simp [s]⟩)
  let transported : Fin s.card → I := fun i =>
    (e ⟨leftEmbedding i, by
      rw [← hs]
      exact s.orderEmbOfFin_mem rfl i⟩).1
  have htransported_strict : StrictMono transported :=
    e.strictMono.comp leftEmbedding.strictMono
  have htransported_mem (i : Fin s.card) : transported i ∈ t := by
    change (e _).1 ∈ (t : Set I)
    rw [ht]
    exact (e _).property
  have htransported : transported = rightEmbedding :=
    Finset.orderEmbOfFin_unique hst.symm htransported_mem htransported_strict
  have hrightFactor : (rightEmbedding : Fin s.card → I) ∘ pattern = b := by
    funext i
    rw [← htransported]
    change (e ⟨leftEmbedding (pattern i), _⟩).1 = b i
    have hleft : leftEmbedding (pattern i) = a i := congrFun hleftFactor i
    rw [rangeOrderIso_apply]
    simpa [hleft] using congrArg Subtype.val (rangeMap_apply h i)
  exact
    { k := s.card
      pattern := pattern
      left := leftEmbedding
      right := rightEmbedding
      left_strictMono := leftEmbedding.strictMono
      right_strictMono := rightEmbedding.strictMono
      left_factor := hleftFactor
      right_factor := hrightFactor }



theorem map_sameOrderType (U : Ultrafilter α) {m n : ℕ}
    (a b : Fin n → Fin m) (h : SameOrderType a b) :
    (fubiniPower U m).map (fun xs => xs ∘ a) =
      (fubiniPower U m).map (fun xs => xs ∘ b) := by
  let factor := orderFactorization h
  have hleft : (fun xs : Fin m → α => xs ∘ a) =
      fun xs => (xs ∘ factor.left) ∘ factor.pattern := by
    funext xs i
    rw [Function.comp_apply, Function.comp_apply, Function.comp_apply,
      ← congrFun factor.left_factor i]
    rfl
  have hright : (fun xs : Fin m → α => xs ∘ b) =
      fun xs => (xs ∘ factor.right) ∘ factor.pattern := by
    funext xs i
    rw [Function.comp_apply, Function.comp_apply, Function.comp_apply,
      ← congrFun factor.right_factor i]
    rfl
  rw [hleft, hright]
  let applyPattern : (Fin factor.k → α) → (Fin n → α) :=
    fun xs => xs ∘ factor.pattern
  let projectLeft : (Fin m → α) → (Fin factor.k → α) :=
    fun xs => xs ∘ factor.left
  let projectRight : (Fin m → α) → (Fin factor.k → α) :=
    fun xs => xs ∘ factor.right
  change (fubiniPower U m).map (applyPattern ∘ projectLeft) =
    (fubiniPower U m).map (applyPattern ∘ projectRight)
  rw [← Ultrafilter.map_map, ← Ultrafilter.map_map,
    map_projection U factor.left factor.left_strictMono,
    map_projection U factor.right factor.right_strictMono]

theorem eventually_eq_of_sameOrderType {β : Type u} [Finite β]
    (U : Ultrafilter α) {m n : ℕ} (a b : Fin n → Fin m)
    (h : SameOrderType a b) (color : (Fin n → α) → β) :
    ∀ᶠ xs in fubiniPower U m, color (xs ∘ a) = color (xs ∘ b) := by
  let leftColor : (Fin m → α) → β := fun xs => color (xs ∘ a)
  let rightColor : (Fin m → α) → β := fun xs => color (xs ∘ b)
  have hprojection := map_sameOrderType U a b h
  have hmap : (fubiniPower U m).map leftColor = (fubiniPower U m).map rightColor := by
    calc
      (fubiniPower U m).map leftColor =
          ((fubiniPower U m).map (fun xs => xs ∘ a)).map color := by
            rw [Ultrafilter.map_map]
            rfl
      _ = ((fubiniPower U m).map (fun xs => xs ∘ b)).map color :=
        congrArg (fun V => V.map color) hprojection
      _ = (fubiniPower U m).map rightColor := by
        rw [Ultrafilter.map_map]
        rfl
  obtain ⟨value, hvalue⟩ := Ultrafilter.eq_pure_of_finite
    ((fubiniPower U m).map leftColor)
  have hleft : ∀ᶠ xs in fubiniPower U m, leftColor xs = value := by
    change leftColor ⁻¹' ({value} : Set β) ∈ fubiniPower U m
    apply Ultrafilter.mem_map.mp
    rw [hvalue]
    rfl
  have hright : ∀ᶠ xs in fubiniPower U m, rightColor xs = value := by
    change rightColor ⁻¹' ({value} : Set β) ∈ fubiniPower U m
    apply Ultrafilter.mem_map.mp
    rw [← hmap, hvalue]
    rfl
  filter_upwards [hleft, hright] with xs hxsLeft hxsRight
  exact hxsLeft.trans hxsRight.symm


noncomputable def freeUltrafilter (α : Type u) [Infinite α] : Ultrafilter α :=
  Ultrafilter.of Filter.cofinite

theorem freeUltrafilter_le_cofinite (α : Type u) [Infinite α] :
    (freeUltrafilter α : Filter α) ≤ Filter.cofinite :=
  Ultrafilter.of_le Filter.cofinite

theorem eventually_avoid_value (U : Ultrafilter α)
    (hfree : (U : Filter α) ≤ Filter.cofinite) (n : ℕ) (x : α) :
    ∀ᶠ xs : Fin n → α in fubiniPower U n, ∀ i, xs i ≠ x := by
  induction n with
  | zero => exact Filter.Eventually.of_forall fun xs i => Fin.elim0 i
  | succ n ih =>
      change ∀ᶠ y : α in (U : Filter α), ∀ᶠ ys : Fin n → α in fubiniPower U n,
        ∀ i, @Fin.cons n (fun _ : Fin (n + 1) => α) y ys i ≠ x
      have hne : ∀ᶠ y in U, y ≠ x :=
        Filter.Eventually.filter_mono hfree (Filter.eventually_cofinite_ne x)
      filter_upwards [hne] with y hy
      filter_upwards [ih] with ys hys
      intro i
      refine Fin.cases hy (fun j => ?_) i
      exact hys j

theorem eventually_injective_fubiniPower (U : Ultrafilter α)
    (hfree : (U : Filter α) ≤ Filter.cofinite) (n : ℕ) :
    ∀ᶠ xs : Fin n → α in fubiniPower U n, Function.Injective xs := by
  induction n with
  | zero => exact Filter.Eventually.of_forall fun xs i => Fin.elim0 i
  | succ n ih =>
      change ∀ᶠ x : α in (U : Filter α), ∀ᶠ xs : Fin n → α in fubiniPower U n,
        Function.Injective (@Fin.cons n (fun _ : Fin (n + 1) => α) x xs)
      refine Filter.Eventually.of_forall fun x => ?_
      filter_upwards [eventually_avoid_value U hfree n x, ih] with xs havoid hinjective
      exact Fin.cons_injective_of_injective
        (by rintro ⟨i, hi⟩; exact havoid i hi) hinjective

end Submission.ModelTheory.Sparse
