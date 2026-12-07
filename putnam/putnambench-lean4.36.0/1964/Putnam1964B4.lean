import Mathlib

open Classical
open scoped InnerProductSpace Topology

abbrev putnam_1964_b4_solution : ℕ → ℕ := fun n => n^2 - n + 2

namespace Putnam1964B4

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def signVec (L : ι → E →ₗ[ℝ] ℝ) (x : E) : ι → SignType :=
  fun i => signHom (L i x)

noncomputable def topes (L : ι → E →ₗ[ℝ] ℝ) : Finset (ι → SignType) :=
  Finset.univ.filter fun s => (∀ i, s i ≠ 0) ∧ ∃ x : E, x ≠ 0 ∧ signVec L x = s

lemma mem_topes {L : ι → E →ₗ[ℝ] ℝ} {s : ι → SignType} :
    s ∈ topes L ↔ (∀ i, s i ≠ 0) ∧ ∃ x : E, x ≠ 0 ∧ signVec L x = s := by
  simp [topes]

lemma sign_eq_pos_iff {a : ℝ} : SignType.sign a = 1 ↔ 0 < a := by
  constructor
  · intro h
    rcases lt_trichotomy a 0 with ha | ha | ha
    · have h' : SignType.sign a = -1 := sign_neg ha
      simp [h'] at h
    · have h' : SignType.sign a = 0 := sign_eq_zero_iff.mpr ha
      simp [h'] at h
    · exact ha
  · exact sign_pos

lemma sign_eq_neg_iff {a : ℝ} : SignType.sign a = -1 ↔ a < 0 := by
  constructor
  · intro h
    rcases lt_trichotomy a 0 with ha | ha | ha
    · exact ha
    · have h' : SignType.sign a = 0 := sign_eq_zero_iff.mpr ha
      simp [h'] at h
    · have h' : SignType.sign a = 1 := sign_pos ha
      simp [h'] at h
  · exact sign_neg

lemma same_nonzero_sign_pos_combo {a b c d : ℝ} {ε : SignType}
    (hc : 0 < c) (hd : 0 < d) (ha : SignType.sign a = ε) (hb : SignType.sign b = ε)
    (hε : ε ≠ 0) :
    SignType.sign (c * a + d * b) = ε := by
  cases ε
  · cases hε rfl
  · have ha_neg : a < 0 := sign_eq_neg_iff.mp ha
    have hb_neg : b < 0 := sign_eq_neg_iff.mp hb
    exact sign_neg (by nlinarith [mul_neg_of_pos_of_neg hc ha_neg,
      mul_neg_of_pos_of_neg hd hb_neg])
  · have ha_pos : 0 < a := sign_eq_pos_iff.mp ha
    have hb_pos : 0 < b := sign_eq_pos_iff.mp hb
    exact sign_pos (by nlinarith [mul_pos hc ha_pos, mul_pos hd hb_pos])

variable [Nontrivial E]

lemma topes_empty_card (L : Empty → E →ₗ[ℝ] ℝ) : (topes L).card = 1 := by
  classical
  have htop : topes L = Finset.univ := by
    ext s
    simp only [mem_topes, Finset.mem_univ, iff_true]
    refine ⟨?_, ?_⟩
    · intro i
      cases i
    · obtain ⟨x, hx⟩ := exists_ne (0 : E)
      exact ⟨x, hx, funext fun i => by cases i⟩
  simp [htop]

noncomputable def consL (g : E →ₗ[ℝ] ℝ) (L : ι → E →ₗ[ℝ] ℝ) :
    Option ι → E →ₗ[ℝ] ℝ
  | none => g
  | some i => L i

noncomputable def tailSign (s : Option ι → SignType) : ι → SignType := fun i => s (some i)

omit [Nontrivial E] in
lemma tail_mem_topes_of_mem_cons {g : E →ₗ[ℝ] ℝ} {L : ι → E →ₗ[ℝ] ℝ}
    {s : Option ι → SignType} (hs : s ∈ topes (consL g L)) :
    tailSign s ∈ topes L := by
  classical
  rw [mem_topes] at hs ⊢
  rcases hs with ⟨hsnz, x, hx0, hsx⟩
  refine ⟨fun i => hsnz (some i), x, hx0, ?_⟩
  ext i
  exact congrFun hsx (some i)

variable [FiniteDimensional ℝ E]

omit [DecidableEq ι] [Nontrivial E] in
lemma exists_pos_preserve_signs {L : ι → E →ₗ[ℝ] ℝ} {s : ι → SignType} {z w : E}
    (hz : signVec L z = s) (hsnz : ∀ i, s i ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ signVec L (z + t • w) = s := by
  classical
  have hev_i : ∀ i : ι, ∀ᶠ t : ℝ in 𝓝 0, SignType.sign (L i (z + t • w)) = s i := by
    intro i
    have hzi : SignType.sign (L i z) = s i := congrFun hz i
    have hne : L i z ≠ 0 := by
      rw [← sign_ne_zero]
      exact hzi.symm ▸ hsnz i
    have hcont₁ : ContinuousAt (fun t : ℝ => L i (z + t • w)) 0 := by
      fun_prop
    have hne0 : L i (z + (0 : ℝ) • w) ≠ 0 := by
      simpa using hne
    have hbase : SignType.sign (L i (z + (0 : ℝ) • w)) = s i := by
      simpa using hzi
    have hcontSign : ContinuousAt SignType.sign (L i (z + (0 : ℝ) • w)) :=
      continuousAt_sign_of_ne_zero hne0
    have hcont : ContinuousAt (fun t : ℝ => SignType.sign (L i (z + t • w))) 0 :=
      hcontSign.comp (x := (0 : ℝ)) (f := fun t : ℝ => L i (z + t • w)) hcont₁
    have hmem :
        ({SignType.sign (L i (z + (0 : ℝ) • w))} : Set SignType) ∈
          𝓝 (SignType.sign (L i (z + (0 : ℝ) • w))) := by
      simp
    have := hcont hmem
    filter_upwards [this] with t ht
    exact ht.trans hbase
  have hev_univ :
      ∀ᶠ t : ℝ in 𝓝 0,
        ∀ i ∈ (Set.univ : Set ι), SignType.sign (L i (z + t • w)) = s i := by
    rw [Filter.eventually_all_finite Set.finite_univ]
    intro i _
    exact hev_i i
  have hev_all : ∀ᶠ t : ℝ in 𝓝 0, ∀ i : ι, SignType.sign (L i (z + t • w)) = s i := by
    filter_upwards [hev_univ] with t ht i
    exact ht i (Set.mem_univ i)
  rcases Metric.eventually_nhds_iff.mp hev_all with ⟨δ, hδpos, hδ⟩
  refine ⟨δ / 2, half_pos hδpos, ?_⟩
  ext i
  exact hδ (by
    rw [Real.dist_eq]
    have hhalf_nonneg : 0 ≤ δ / 2 := le_of_lt (half_pos hδpos)
    rw [sub_zero, abs_of_nonneg hhalf_nonneg]
    nlinarith [hδpos]) i

noncomputable def restrictKer (g : E →ₗ[ℝ] ℝ) (L : ι → E →ₗ[ℝ] ℝ) :
    ι → (LinearMap.ker g) →ₗ[ℝ] ℝ :=
  fun i => (L i).comp (LinearMap.ker g).subtype

noncomputable def extendSign (ε : SignType) (s : ι → SignType) : Option ι → SignType
  | none => ε
  | some i => s i

omit [Fintype ι] [DecidableEq ι] [Nontrivial E] [FiniteDimensional ℝ E] in
lemma exists_apply_ne_zero {g : E →ₗ[ℝ] ℝ} (hg : g ≠ 0) : ∃ w : E, g w ≠ 0 := by
  classical
  by_contra h
  push_neg at h
  apply hg
  ext w
  exact h w

omit [Fintype ι] [DecidableEq ι] [Nontrivial E] [FiniteDimensional ℝ E] in
lemma exists_vec_with_sign {g : E →ₗ[ℝ] ℝ} (hg : g ≠ 0) {ε : SignType} (hε : ε ≠ 0) :
    ∃ w : E, SignType.sign (g w) = ε := by
  classical
  rcases exists_apply_ne_zero (E := E) hg with ⟨w, hw⟩
  cases ε
  · cases hε rfl
  · rcases lt_trichotomy (g w) 0 with hneg | hzero | hpos
    · exact ⟨w, by simpa using sign_neg hneg⟩
    · cases hw hzero
    · refine ⟨-w, ?_⟩
      have : g (-w) < 0 := by
        simpa using neg_neg_of_pos hpos
      simpa using sign_neg this
  · rcases lt_trichotomy (g w) 0 with hneg | hzero | hpos
    · refine ⟨-w, ?_⟩
      have : 0 < g (-w) := by
        simpa using neg_pos_of_neg hneg
      simpa using sign_pos this
    · cases hw hzero
    · exact ⟨w, by simpa using sign_pos hpos⟩

omit [Nontrivial E] in
lemma extend_mem_topes_cons_of_restrict {g : E →ₗ[ℝ] ℝ} {L : ι → E →ₗ[ℝ] ℝ}
    (hg : g ≠ 0) {s : ι → SignType} (hs : s ∈ topes (restrictKer g L))
    {ε : SignType} (hε : ε ≠ 0) :
    extendSign ε s ∈ topes (consL g L) := by
  classical
  rw [mem_topes] at hs ⊢
  rcases hs with ⟨hsnz, z, hz0, hzs⟩
  rcases exists_vec_with_sign (E := E) hg hε with ⟨w, hwε⟩
  have hzsign : signVec L (z : E) = s := by
    ext i
    exact congrFun hzs i
  rcases exists_pos_preserve_signs (L := L) (s := s) (z := (z : E)) (w := w) hzsign hsnz with
    ⟨t, htpos, htL⟩
  refine ⟨?_, (z : E) + t • w, ?_, ?_⟩
  · intro o
    cases o with
    | none => exact hε
    | some i => exact hsnz i
  · intro hzero
    have hgval : g ((z : E) + t • w) = t * g w := by
      simp [map_add, map_smul]
    have hsigng : SignType.sign (g ((z : E) + t • w)) = ε := by
      rw [hgval, sign_mul, sign_pos htpos, one_mul, hwε]
    have : 0 = ε := by
      simpa [hzero] using hsigng
    exact hε this.symm
  · ext o
    cases o with
    | none =>
        have hgval : g ((z : E) + t • w) = t * g w := by
          simp [map_add, map_smul]
        change SignType.sign (g ((z : E) + t • w)) = ε
        rw [hgval, sign_mul, sign_pos htpos, one_mul, hwε]
    | some i =>
        exact congrFun htL i

omit [Nontrivial E] [FiniteDimensional ℝ E] in
lemma restrict_mem_topes_of_pos_neg_extensions [Nonempty ι]
    {g : E →ₗ[ℝ] ℝ} {L : ι → E →ₗ[ℝ] ℝ} {s : ι → SignType}
    (hpos : extendSign 1 s ∈ topes (consL g L))
    (hneg : extendSign (-1) s ∈ topes (consL g L)) :
    s ∈ topes (restrictKer g L) := by
  classical
  rw [mem_topes] at hpos hneg ⊢
  rcases hpos with ⟨hposnz, x, hx0, hxsign⟩
  rcases hneg with ⟨hnegnz, y, hy0, hysign⟩
  have hxg : SignType.sign (g x) = 1 := congrFun hxsign none
  have hyg : SignType.sign (g y) = -1 := congrFun hysign none
  have hxg_pos : 0 < g x := sign_eq_pos_iff.mp hxg
  have hyg_neg : g y < 0 := sign_eq_neg_iff.mp hyg
  let z : E := (-(g y)) • x + (g x) • y
  have hzker : g z = 0 := by
    simp [z, map_add, map_smul]
    ring
  refine ⟨fun i => hposnz (some i), ⟨z, hzker⟩, ?_, ?_⟩
  · intro hz0
    let i0 : ι := Classical.choice ‹Nonempty ι›
    have hzsign_i0 :
        SignType.sign ((restrictKer g L i0) ⟨z, hzker⟩) = s i0 := by
      have hx_i0 : SignType.sign (L i0 x) = s i0 := congrFun hxsign (some i0)
      have hy_i0 : SignType.sign (L i0 y) = s i0 := congrFun hysign (some i0)
      change SignType.sign (L i0 z) = s i0
      have hzval : L i0 z = (-(g y)) * L i0 x + (g x) * L i0 y := by
        simp [z, map_add, map_smul]
      rw [hzval]
      exact same_nonzero_sign_pos_combo (by nlinarith) hxg_pos hx_i0 hy_i0 (hposnz (some i0))
    have hzsign_zero :
        SignType.sign ((restrictKer g L i0) ⟨z, hzker⟩) = 0 := by
      simp [hz0]
    exact hposnz (some i0) (hzsign_i0.symm.trans hzsign_zero)
  · ext i
    have hx_i : SignType.sign (L i x) = s i := congrFun hxsign (some i)
    have hy_i : SignType.sign (L i y) = s i := congrFun hysign (some i)
    change SignType.sign (L i z) = s i
    have hzval : L i z = (-(g y)) * L i x + (g x) * L i y := by
      simp [z, map_add, map_smul]
    rw [hzval]
    exact same_nonzero_sign_pos_combo (by nlinarith) hxg_pos hx_i hy_i (hposnz (some i))

omit [Nontrivial E] [FiniteDimensional ℝ E] in
lemma restrict_mem_topes_of_neg_pos_extensions [Nonempty ι]
    {g : E →ₗ[ℝ] ℝ} {L : ι → E →ₗ[ℝ] ℝ} {s : ι → SignType}
    (hneg : extendSign (-1) s ∈ topes (consL g L))
    (hpos : extendSign 1 s ∈ topes (consL g L)) :
    s ∈ topes (restrictKer g L) :=
  restrict_mem_topes_of_pos_neg_extensions hpos hneg

noncomputable def extensionFiber (g : E →ₗ[ℝ] ℝ) (L : ι → E →ₗ[ℝ] ℝ)
    (s : ι → SignType) : Finset (Option ι → SignType) :=
  (topes (consL g L)).filter fun t => tailSign t = s

omit [Nontrivial E] [FiniteDimensional ℝ E] in
lemma mem_extensionFiber {g : E →ₗ[ℝ] ℝ} {L : ι → E →ₗ[ℝ] ℝ}
    {s : ι → SignType} {t : Option ι → SignType} :
    t ∈ extensionFiber g L s ↔ t ∈ topes (consL g L) ∧ tailSign t = s := by
  simp [extensionFiber]

omit [Nontrivial E] in
lemma extensionFiber_eq_pair_of_restrict [Nonempty ι]
    {g : E →ₗ[ℝ] ℝ} {L : ι → E →ₗ[ℝ] ℝ} (hg : g ≠ 0)
    {s : ι → SignType} (hs : s ∈ topes (restrictKer g L)) :
    extensionFiber g L s = {extendSign 1 s, extendSign (-1) s} := by
  classical
  ext t
  constructor
  · intro ht
    rw [mem_extensionFiber] at ht
    rcases ht with ⟨ht_topes, htail⟩
    rw [mem_topes] at ht_topes
    rcases ht_topes with ⟨htnz, x, hx0, htx⟩
    cases hnone : t none
    · exact False.elim (htnz none hnone)
    · rw [Finset.mem_insert, Finset.mem_singleton]
      right
      ext o
      cases o with
      | none => simp [extendSign, hnone]
      | some i =>
          exact congrFun htail i
    · rw [Finset.mem_insert, Finset.mem_singleton]
      left
      ext o
      cases o with
      | none => simp [extendSign, hnone]
      | some i =>
          exact congrFun htail i
  · intro ht
    rw [mem_extensionFiber]
    rcases Finset.mem_insert.mp ht with htpos | htneg
    · subst htpos
      refine ⟨extend_mem_topes_cons_of_restrict hg hs (by simp), ?_⟩
      ext i
      rfl
    · have htneg' : t = extendSign (-1) s := by
        simpa using htneg
      subst htneg'
      refine ⟨extend_mem_topes_cons_of_restrict hg hs (by simp), ?_⟩
      ext i
      rfl

omit [Nontrivial E] in
lemma extensionFiber_card_of_restrict [Nonempty ι]
    {g : E →ₗ[ℝ] ℝ} {L : ι → E →ₗ[ℝ] ℝ} (hg : g ≠ 0)
    {s : ι → SignType} (hs : s ∈ topes (restrictKer g L)) :
    (extensionFiber g L s).card = 2 := by
  classical
  rw [extensionFiber_eq_pair_of_restrict hg hs]
  have hne : extendSign 1 s ≠ extendSign (-1) s := by
    intro h
    have := congrFun h none
    simp [extendSign] at this
  simp [hne]

omit [Nontrivial E] [FiniteDimensional ℝ E] in
lemma extensionFiber_card_of_not_restrict [Nonempty ι]
    {g : E →ₗ[ℝ] ℝ} {L : ι → E →ₗ[ℝ] ℝ}
    {s : ι → SignType} (hsL : s ∈ topes L) (hsnot : s ∉ topes (restrictKer g L)) :
    (extensionFiber g L s).card = 1 := by
  classical
  rw [Finset.card_eq_one]
  rw [mem_topes] at hsL
  rcases hsL with ⟨hsnz, x, hx0, hxsign⟩
  have hgx_ne : g x ≠ 0 := by
    intro hgx
    apply hsnot
    rw [mem_topes]
    refine ⟨hsnz, ⟨x, hgx⟩, ?_, ?_⟩
    · intro h
      exact hx0 (by simpa using congrArg Subtype.val h)
    · ext i
      exact congrFun hxsign i
  let ε : SignType := SignType.sign (g x)
  have hε : ε ≠ 0 := by
    change SignType.sign (g x) ≠ 0
    rw [sign_ne_zero]
    exact hgx_ne
  refine ⟨extendSign ε s, ?_⟩
  ext t
  constructor
  · intro ht
    rw [mem_extensionFiber] at ht
    rcases ht with ⟨httopes, httail⟩
    rw [mem_topes] at httopes
    rcases httopes with ⟨htnz, y, hy0, hysign⟩
    have ht_none_ne : t none ≠ 0 := htnz none
    have hsame_tail : ∀ i, t (some i) = s i := congrFun httail
    cases ht_none : t none
    · exact False.elim (ht_none_ne ht_none)
    · have hneg : extendSign (-1) s ∈ topes (consL g L) := by
        rw [mem_topes]
        refine ⟨?_, y, hy0, ?_⟩
        · intro o
          cases o with
          | none =>
              change (-1 : SignType) ≠ 0
              simp
          | some i => exact hsnz i
        · ext o
          cases o with
          | none =>
              exact (congrFun hysign none).trans ht_none
          | some i =>
              exact (congrFun hysign (some i)).trans (hsame_tail i)
      cases hεcase : ε
      · exact False.elim (hε hεcase)
      · rw [Finset.mem_singleton]
        ext o
        cases o with
        | none => simp [extendSign, ht_none]
        | some i => exact hsame_tail i
      · have hpos : extendSign 1 s ∈ topes (consL g L) := by
          rw [mem_topes]
          refine ⟨?_, x, hx0, ?_⟩
          · intro o
            cases o with
            | none =>
                change (1 : SignType) ≠ 0
                simp
            | some i => exact hsnz i
          · ext o
            cases o with
            | none =>
                change SignType.sign (g x) = 1
                simpa [ε] using hεcase
            | some i =>
                exact congrFun hxsign i
        exact False.elim (hsnot (restrict_mem_topes_of_neg_pos_extensions hneg hpos))
    · have hpos : extendSign 1 s ∈ topes (consL g L) := by
        rw [mem_topes]
        refine ⟨?_, y, hy0, ?_⟩
        · intro o
          cases o with
          | none =>
              change (1 : SignType) ≠ 0
              simp
          | some i => exact hsnz i
        · ext o
          cases o with
          | none =>
              exact (congrFun hysign none).trans ht_none
          | some i =>
              exact (congrFun hysign (some i)).trans (hsame_tail i)
      cases hεcase : ε
      · exact False.elim (hε hεcase)
      · have hneg : extendSign (-1) s ∈ topes (consL g L) := by
          rw [mem_topes]
          refine ⟨?_, x, hx0, ?_⟩
          · intro o
            cases o with
            | none =>
                change (-1 : SignType) ≠ 0
                simp
            | some i => exact hsnz i
          · ext o
            cases o with
            | none =>
                change SignType.sign (g x) = -1
                simpa [ε] using hεcase
            | some i =>
                exact congrFun hxsign i
        exact False.elim (hsnot (restrict_mem_topes_of_pos_neg_extensions hpos hneg))
      · rw [Finset.mem_singleton]
        ext o
        cases o with
        | none => simp [extendSign, ht_none]
        | some i => exact hsame_tail i
  · intro ht
    have ht_eq : t = extendSign ε s := by
      simpa using ht
    subst t
    rw [mem_extensionFiber, mem_topes]
    refine ⟨⟨?_, x, hx0, ?_⟩, ?_⟩
    · intro o
      cases o with
      | none => exact hε
      | some i => exact hsnz i
    · ext o
      cases o with
      | none => rfl
      | some i => exact congrFun hxsign i
    · ext i
      rfl

omit [Nontrivial E] [FiniteDimensional ℝ E] in
lemma mem_topes_of_mem_restrict {g : E →ₗ[ℝ] ℝ} {L : ι → E →ₗ[ℝ] ℝ}
    {s : ι → SignType} (hs : s ∈ topes (restrictKer g L)) :
    s ∈ topes L := by
  classical
  rw [mem_topes] at hs ⊢
  rcases hs with ⟨hsnz, z, hz0, hzsign⟩
  refine ⟨hsnz, (z : E), ?_, ?_⟩
  · intro hz
    exact hz0 (Subtype.ext hz)
  · ext i
    exact congrFun hzsign i

omit [Nontrivial E] in
lemma topes_cons_card_eq [Nonempty ι]
    {g : E →ₗ[ℝ] ℝ} {L : ι → E →ₗ[ℝ] ℝ} (hg : g ≠ 0) :
    (topes (consL g L)).card = (topes L).card + (topes (restrictKer g L)).card := by
  classical
  let A : Finset (Option ι → SignType) := topes (consL g L)
  let B : Finset (ι → SignType) := topes L
  let K : Finset (ι → SignType) := topes (restrictKer g L)
  have hmaps : Set.MapsTo tailSign (A : Set (Option ι → SignType)) (B : Set (ι → SignType)) := by
    intro t ht
    exact tail_mem_topes_of_mem_cons ht
  have hcard := Finset.card_eq_sum_card_fiberwise (f := tailSign) (s := A) (t := B) hmaps
  have hfiber (s : ι → SignType) (hsB : s ∈ B) :
      ({t ∈ A | tailSign t = s}).card = if s ∈ K then 2 else 1 := by
    by_cases hsK : s ∈ K
    · have := extensionFiber_card_of_restrict (g := g) (L := L) hg (s := s) hsK
      simpa [A, K, extensionFiber, hsK] using this
    · have := extensionFiber_card_of_not_restrict (g := g) (L := L) (s := s) hsB hsK
      simpa [A, K, extensionFiber, hsK] using this
  have hsum :
      (∑ s ∈ B, ({t ∈ A | tailSign t = s}).card) =
        (∑ s ∈ B, (if s ∈ K then 2 else 1)) := by
    refine Finset.sum_congr rfl ?_
    intro s hs
    exact hfiber s hs
  have hfilter : B.filter (fun s => s ∈ K) = K := by
    ext s
    by_cases hsK : s ∈ K
    · have hsB : s ∈ B := mem_topes_of_mem_restrict hsK
      simp [hsK, hsB]
    · simp [hsK]
  have hsum_if :
      (∑ s ∈ B, (if s ∈ K then 2 else 1)) = B.card + K.card := by
    calc
      (∑ s ∈ B, (if s ∈ K then 2 else 1))
          = (∑ s ∈ B, (1 + if s ∈ K then 1 else 0)) := by
              refine Finset.sum_congr rfl ?_
              intro s hs
              by_cases hsK : s ∈ K <;> simp [hsK]
      _ = (∑ s ∈ B, 1) + (∑ s ∈ B, (if s ∈ K then 1 else 0)) := by
              rw [Finset.sum_add_distrib]
      _ = B.card + (B.filter (fun s => s ∈ K)).card := by
              rw [Finset.card_eq_sum_ones]
              rw [Finset.card_filter]
      _ = B.card + K.card := by
              rw [hfilter]
  calc
    (topes (consL g L)).card = A.card := rfl
    _ = ∑ s ∈ B, ({t ∈ A | tailSign t = s}).card := hcard
    _ = ∑ s ∈ B, (if s ∈ K then 2 else 1) := hsum
    _ = B.card + K.card := hsum_if
    _ = (topes L).card + (topes (restrictKer g L)).card := rfl

omit [Nontrivial E] [FiniteDimensional ℝ E] in
lemma topes_line_card [Nonempty ι]
    {L : ι → E →ₗ[ℝ] ℝ} {x₀ : E} (hx₀ : x₀ ≠ 0)
    (hspan : ∀ y : E, ∃ c : ℝ, c • x₀ = y) (hL : ∀ i, L i ≠ 0) :
    (topes L).card = 2 := by
  classical
  let spos : ι → SignType := signVec L x₀
  let sneg : ι → SignType := signVec L (-x₀)
  have hLx₀ (i : ι) : L i x₀ ≠ 0 := by
    intro hzero
    apply hL i
    ext y
    rcases hspan y with ⟨c, hc⟩
    calc
      L i y = L i (c • x₀) := by rw [hc]
      _ = c * L i x₀ := by simp
      _ = 0 := by simp [hzero]
  have hspos : spos ∈ topes L := by
    rw [mem_topes]
    refine ⟨?_, x₀, hx₀, rfl⟩
    intro i
    change SignType.sign (L i x₀) ≠ 0
    rw [sign_ne_zero]
    exact hLx₀ i
  have hsneg : sneg ∈ topes L := by
    rw [mem_topes]
    refine ⟨?_, -x₀, neg_ne_zero.mpr hx₀, rfl⟩
    intro i
    change SignType.sign (L i (-x₀)) ≠ 0
    rw [sign_ne_zero]
    simpa using neg_ne_zero.mpr (hLx₀ i)
  have hs_ne : spos ≠ sneg := by
    let i₀ : ι := Classical.choice ‹Nonempty ι›
    intro h
    have hi := congrFun h i₀
    change SignType.sign (L i₀ x₀) = SignType.sign (L i₀ (-x₀)) at hi
    have hxi := hLx₀ i₀
    rcases lt_trichotomy (L i₀ x₀) 0 with hneg | hzero | hpos
    · have hleft : SignType.sign (L i₀ x₀) = -1 := sign_neg hneg
      have hright : SignType.sign (L i₀ (-x₀)) = 1 := by
        have : 0 < L i₀ (-x₀) := by
          simpa using neg_pos_of_neg hneg
        exact sign_pos this
      have hright' : SignType.sign (-(L i₀ x₀)) = 1 := by
        simpa using hright
      simp [hleft, hright'] at hi
    · exact hxi hzero
    · have hleft : SignType.sign (L i₀ x₀) = 1 := sign_pos hpos
      have hright : SignType.sign (L i₀ (-x₀)) = -1 := by
        have : L i₀ (-x₀) < 0 := by
          simpa using neg_neg_of_pos hpos
        exact sign_neg this
      have hright' : SignType.sign (-(L i₀ x₀)) = -1 := by
        simpa using hright
      simp [hleft, hright'] at hi
  have htopes : topes L = {spos, sneg} := by
    ext s
    constructor
    · intro hs
      rw [mem_topes] at hs
      rcases hs with ⟨hsnz, y, hy0, hysign⟩
      rcases hspan y with ⟨c, hc⟩
      have hc_ne : c ≠ 0 := by
        intro hc0
        apply hy0
        rw [← hc, hc0]
        simp
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases lt_trichotomy c 0 with hcneg | hczero | hcpos
      · right
        ext i
        have hyval : L i y = c * L i x₀ := by
          rw [← hc]
          simp
        have hnegval : L i (-x₀) = (-1 : ℝ) * L i x₀ := by
          simp
        have hsign : SignType.sign (L i y) = SignType.sign (L i (-x₀)) := by
          rw [hyval, hnegval, sign_mul, sign_mul, sign_neg hcneg]
          have hmone : SignType.sign (-1 : ℝ) = -1 := sign_neg (by norm_num)
          rw [hmone]
        exact (congrFun hysign i).symm.trans hsign
      · exact False.elim (hc_ne hczero)
      · left
        ext i
        have hyval : L i y = c * L i x₀ := by
          rw [← hc]
          simp
        have hsign : SignType.sign (L i y) = SignType.sign (L i x₀) := by
          rw [hyval, sign_mul, sign_pos hcpos, one_mul]
        exact (congrFun hysign i).symm.trans hsign
    · intro hs
      rw [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl
      · exact hspos
      · exact hsneg
  rw [htopes]
  simp [hs_ne]

omit [Nontrivial E] [FiniteDimensional ℝ E] in
lemma topes_reindex_card {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : κ ≃ ι) (L : ι → E →ₗ[ℝ] ℝ) :
    (topes (fun k : κ => L (e k))).card = (topes L).card := by
  classical
  let se : (κ → SignType) ≃ (ι → SignType) := {
    toFun s := fun i => s (e.symm i)
    invFun t := fun k => t (e k)
    left_inv s := by
      ext k
      simp
    right_inv t := by
      ext i
      simp
  }
  refine Finset.card_equiv se ?_
  intro s
  rw [mem_topes, mem_topes]
  constructor
  · rintro ⟨hsnz, x, hx0, hsx⟩
    refine ⟨?_, x, hx0, ?_⟩
    · intro i
      exact hsnz (e.symm i)
    · ext i
      simpa [se, signVec] using congrFun hsx (e.symm i)
  · rintro ⟨hsnz, x, hx0, hsx⟩
    refine ⟨?_, x, hx0, ?_⟩
    · intro k
      simpa [se] using hsnz (e k)
    · ext k
      simpa [se, signVec] using congrFun hsx (e k)

def finSuccEquivOption (n : ℕ) : Fin (n + 1) ≃ Option (Fin n) where
  toFun i := Fin.cases none (fun j => some j) i
  invFun o :=
    match o with
    | none => 0
    | some j => j.succ
  left_inv i := by
    cases i using Fin.cases with
    | zero => rfl
    | succ i => rfl
  right_inv o := by
    cases o <;> rfl

omit [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Nontrivial E] [FiniteDimensional ℝ E] in
lemma linearMap_range_eq_top_of_ne {V : Type*} [AddCommGroup V] [Module ℝ V]
    {f : V →ₗ[ℝ] ℝ} (hf : f ≠ 0) :
    LinearMap.range f = ⊤ := by
  classical
  rw [LinearMap.range_eq_top]
  have hne : ∃ x : V, f x ≠ 0 := by
    by_contra h
    push_neg at h
    apply hf
    ext x
    exact h x
  rcases hne with ⟨x, hx⟩
  intro y
  refine ⟨(y / f x) • x, ?_⟩
  simp [hx]

omit [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Nontrivial E] in
lemma finrank_ker_add_one_of_linearMap_ne {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {f : V →ₗ[ℝ] ℝ} (hf : f ≠ 0) :
    Module.finrank ℝ (LinearMap.ker f) + 1 = Module.finrank ℝ V := by
  have hrank := LinearMap.finrank_range_add_finrank_ker f
  rw [linearMap_range_eq_top_of_ne hf, finrank_top, Module.finrank_self] at hrank
  omega

omit [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Nontrivial E] in
lemma finrank_ker_eq_of_finrank_eq_succ {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {f : V →ₗ[ℝ] ℝ} (hf : f ≠ 0) {d : ℕ}
    (hdim : Module.finrank ℝ V = d + 1) :
    Module.finrank ℝ (LinearMap.ker f) = d := by
  have h := finrank_ker_add_one_of_linearMap_ne (V := V) hf
  omega

omit [Nontrivial E] [FiniteDimensional ℝ E] in
lemma topes_unique_card [Unique ι] {L : ι → E →ₗ[ℝ] ℝ} (hL : L default ≠ 0) :
    (topes L).card = 2 := by
  classical
  let spos : ι → SignType := fun _ => 1
  let sneg : ι → SignType := fun _ => -1
  have hspos : spos ∈ topes L := by
    rcases exists_vec_with_sign (E := E) hL (by simp : (1 : SignType) ≠ 0) with ⟨x, hx⟩
    rw [mem_topes]
    refine ⟨?_, x, ?_, ?_⟩
    · intro i
      simp [spos]
    · intro hx0
      simp [hx0] at hx
    · ext i
      have hi : i = default := Subsingleton.elim i default
      subst hi; simpa [spos, signVec] using hx
  have hsneg : sneg ∈ topes L := by
    rcases exists_vec_with_sign (E := E) hL (by simp : (-1 : SignType) ≠ 0) with ⟨x, hx⟩
    rw [mem_topes]
    refine ⟨?_, x, ?_, ?_⟩
    · intro i
      simp [sneg]
    · intro hx0
      simp [hx0] at hx
    · ext i
      have hi : i = default := Subsingleton.elim i default
      subst hi; simpa [sneg, signVec] using hx
  have hs_ne : spos ≠ sneg := by
    intro h
    have := congrFun h default
    simp [spos, sneg] at this
  have htopes : topes L = {spos, sneg} := by
    ext s
    constructor
    · intro hs
      rw [mem_topes] at hs
      rcases hs with ⟨hsnz, x, hx0, hsx⟩
      have hsd : s default ≠ 0 := hsnz default
      rw [Finset.mem_insert, Finset.mem_singleton]
      cases hcase : s default
      · exact False.elim (hsd hcase)
      · right
        ext i
        have hi : i = default := Subsingleton.elim i default
        simp [sneg, hi, hcase]
      · left
        ext i
        have hi : i = default := Subsingleton.elim i default
        simp [spos, hi, hcase]
    · intro hs
      rw [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl
      · exact hspos
      · exact hsneg
  rw [htopes]
  simp [hs_ne]

omit [FiniteDimensional ℝ E] in
lemma topes_fin_zero_card (L : Fin 0 → E →ₗ[ℝ] ℝ) : (topes L).card = 1 := by
  classical
  have h := topes_reindex_card (E := E) (κ := Empty) (ι := Fin 0)
    (e := (Equiv.equivEmpty (Fin 0)).symm) L
  simpa [topes_empty_card] using h.symm

omit [Nontrivial E] [FiniteDimensional ℝ E] in
lemma topes_fin_succ_card_eq {m : ℕ} (L : Fin (m + 1) → E →ₗ[ℝ] ℝ) :
    (topes L).card = (topes (consL (L 0) (fun i : Fin m => L i.succ))).card := by
  rw [← topes_reindex_card (e := (finSuccEquivOption m).symm) L]
  have hfun :
      (fun o : Option (Fin m) => L ((finSuccEquivOption m).symm o)) =
        consL (L 0) (fun i : Fin m => L i.succ) := by
    funext o
    cases o <;> rfl
  rw [hfun]

lemma topes_plane_card {m : ℕ} {L : Fin m → E →ₗ[ℝ] ℝ}
    (hdim : Module.finrank ℝ E = 2) (hL : ∀ i, L i ≠ 0)
    (hkerinj : Function.Injective fun i => LinearMap.ker (L i)) :
    (topes L).card = if m = 0 then 1 else 2 * m := by
  classical
  induction m with
  | zero =>
      simp [topes_fin_zero_card L]
  | succ m ih =>
      cases m with
      | zero =>
          have hcard := topes_unique_card (ι := Fin 1) (E := E) (L := L) (hL default)
          simpa using hcard
      | succ k =>
          let g : E →ₗ[ℝ] ℝ := L 0
          let Lt : Fin (k + 1) → E →ₗ[ℝ] ℝ := fun i => L i.succ
          have htail_nonzero : ∀ i, Lt i ≠ 0 := by
            intro i
            exact hL i.succ
          have htail_kerinj : Function.Injective fun i => LinearMap.ker (Lt i) := by
            intro i j hij
            exact (Fin.succ_injective (k + 1)) (hkerinj hij)
          have htail_card : (topes Lt).card = 2 * (k + 1) := by
            have h := ih (L := Lt) htail_nonzero htail_kerinj
            simpa using h
          have hg : g ≠ 0 := hL 0
          have hker_g_dim : Module.finrank ℝ (LinearMap.ker g) = 1 := by
            exact finrank_ker_eq_of_finrank_eq_succ (V := E) hg hdim
          have hres_nonzero : ∀ i, restrictKer g Lt i ≠ 0 := by
            intro i hzero
            have hle : LinearMap.ker g ≤ LinearMap.ker (Lt i) := by
              intro x hx
              have hxzero : (restrictKer g Lt i) ⟨x, hx⟩ = 0 := by
                rw [hzero]
                rfl
              simpa [restrictKer] using hxzero
            have hker_Lt_dim : Module.finrank ℝ (LinearMap.ker (Lt i)) = 1 := by
              exact finrank_ker_eq_of_finrank_eq_succ (V := E) (htail_nonzero i) hdim
            have hkereq : LinearMap.ker g = LinearMap.ker (Lt i) := by
              exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hker_g_dim, hker_Lt_dim])
            have hidx : (0 : Fin (Nat.succ (Nat.succ k))) = i.succ := hkerinj hkereq
            exact (Fin.succ_ne_zero i) hidx.symm
          haveI : Nontrivial (LinearMap.ker g) :=
            Module.nontrivial_of_finrank_eq_succ hker_g_dim
          obtain ⟨x₀, hx₀⟩ := exists_ne (0 : LinearMap.ker g)
          have hspan : ∀ y : LinearMap.ker g, ∃ c : ℝ, c • x₀ = y :=
            (finrank_eq_one_iff_of_nonzero' (K := ℝ) x₀ hx₀).mp hker_g_dim
          have hres_card : (topes (restrictKer g Lt)).card = 2 :=
            topes_line_card (L := restrictKer g Lt) hx₀ hspan hres_nonzero
          calc
            (topes L).card
                = (topes (consL g Lt)).card := by
                    simpa [g, Lt] using topes_fin_succ_card_eq L
            _ = (topes Lt).card + (topes (restrictKer g Lt)).card :=
                    topes_cons_card_eq (g := g) (L := Lt) hg
            _ = 2 * (k + 1) + 2 := by rw [htail_card, hres_card]
            _ = 2 * Nat.succ (Nat.succ k) := by omega

abbrev E3 := EuclideanSpace ℝ (Fin 3)

lemma norm_inv_norm_smul_eq_one {x : E3} (hx : x ≠ 0) :
    ‖(‖x‖)⁻¹ • x‖ = 1 := by
  have hxnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  calc
    ‖(‖x‖)⁻¹ • x‖ = ‖(‖x‖)⁻¹‖ * ‖x‖ := by simp [norm_smul]
    _ = |(‖x‖)⁻¹| * ‖x‖ := by rw [Real.norm_eq_abs]
    _ = (‖x‖)⁻¹ * ‖x‖ := by rw [abs_of_pos (inv_pos.mpr hxnorm_pos)]
    _ = 1 := inv_mul_cancel₀ hxnorm_pos.ne'

noncomputable def normalL {n : ℕ} (v : Fin n → E3) : Fin n → E3 →ₗ[ℝ] ℝ :=
  fun i =>
    { toFun := fun x => ⟪v i, x⟫_ℝ
      map_add' := by
        intro x y
        exact inner_add_right (v i) x y
      map_smul' := by
        intro c x
        exact real_inner_smul_right (v i) x c }

@[simp]
lemma normalL_apply {n : ℕ} (v : Fin n → E3) (i : Fin n) (x : E3) :
    normalL v i x = ⟪v i, x⟫_ℝ :=
  rfl

lemma normalL_ne_zero {n : ℕ} {v : Fin n → E3} (hv' : ∀ i, v i ≠ 0) (i : Fin n) :
    normalL v i ≠ 0 := by
  intro h
  have hval : normalL v i (v i) = 0 := by
    rw [h]
    rfl
  have : ⟪v i, v i⟫_ℝ = 0 := by
    simpa using hval
  exact hv' i (inner_self_eq_zero.mp this)

lemma normalL_kernel_injective {n : ℕ}
    (C : Fin n → Set E3) (v : Fin n → E3)
    (hv : ∀ i, C i = Metric.sphere 0 1 ∩ {x : E3 | ⟪v i, x⟫_ℝ = 0})
    (hCinj : Function.Injective C) :
    Function.Injective fun i => LinearMap.ker (normalL v i) := by
  classical
  intro i j hker
  apply hCinj
  rw [hv i, hv j]
  ext x
  constructor
  · rintro ⟨hxs, hxi⟩
    refine ⟨hxs, ?_⟩
    have hxker : x ∈ LinearMap.ker (normalL v i) := by
      simpa [LinearMap.mem_ker] using hxi
    have hxker' : x ∈ LinearMap.ker (normalL v j) := by
      simpa [hker] using hxker
    simpa [LinearMap.mem_ker] using hxker'
  · rintro ⟨hxs, hxj⟩
    refine ⟨hxs, ?_⟩
    have hxker : x ∈ LinearMap.ker (normalL v j) := by
      simpa [LinearMap.mem_ker] using hxj
    have hxker' : x ∈ LinearMap.ker (normalL v i) := by
      simpa [hker] using hxker
    simpa [LinearMap.mem_ker] using hxker'

lemma normalL_restrict_tail_ne_zero {m : ℕ}
    (C : Fin (m + 1) → Set E3) (v : Fin (m + 1) → E3)
    (hv : ∀ i, C i = Metric.sphere 0 1 ∩ {x : E3 | ⟪v i, x⟫_ℝ = 0})
    (hv' : ∀ i, v i ≠ 0) (hCinj : Function.Injective C) (i : Fin m) :
    restrictKer (normalL v 0) (fun j : Fin m => normalL v j.succ) i ≠ 0 := by
  classical
  intro hzero
  have hdim3 : Module.finrank ℝ E3 = 2 + 1 := by
    rw [finrank_euclideanSpace_fin]
  have hkerinj := normalL_kernel_injective C v hv hCinj
  let g : E3 →ₗ[ℝ] ℝ := normalL v 0
  let Lt : Fin m → E3 →ₗ[ℝ] ℝ := fun j => normalL v j.succ
  have hg : g ≠ 0 := normalL_ne_zero hv' 0
  have hLti : Lt i ≠ 0 := normalL_ne_zero hv' i.succ
  have hker_g_dim : Module.finrank ℝ (LinearMap.ker g) = 2 :=
    finrank_ker_eq_of_finrank_eq_succ (V := E3) hg hdim3
  have hker_Lti_dim : Module.finrank ℝ (LinearMap.ker (Lt i)) = 2 :=
    finrank_ker_eq_of_finrank_eq_succ (V := E3) hLti hdim3
  have hle : LinearMap.ker g ≤ LinearMap.ker (Lt i) := by
    intro x hx
    have hxzero : (restrictKer g Lt i) ⟨x, hx⟩ = 0 := by
      rw [hzero]
      rfl
    simpa [restrictKer] using hxzero
  have hkereq : LinearMap.ker g = LinearMap.ker (Lt i) := by
    exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hker_g_dim, hker_Lti_dim])
  have hidx : (0 : Fin (m + 1)) = i.succ := hkerinj hkereq
  exact (Fin.succ_ne_zero i) hidx.symm

lemma normalL_restrict_tail_kernel_injective {m : ℕ}
    (C : Fin (m + 1) → Set E3) (v : Fin (m + 1) → E3)
    (hv : ∀ i, C i = Metric.sphere 0 1 ∩ {x : E3 | ⟪v i, x⟫_ℝ = 0})
    (hv' : ∀ i, v i ≠ 0) (hCinj : Function.Injective C)
    (hT₂ : ∀ᵉ (x ∈ Metric.sphere (0 : E3) 1) (y ∈ Metric.sphere (0 : E3) 1),
      (Finset.univ.filter (fun i => {x, y} ⊆ (C i))).card ≤ 2) :
    Function.Injective fun i : Fin m =>
      LinearMap.ker (restrictKer (normalL v 0) (fun j : Fin m => normalL v j.succ) i) := by
  classical
  intro i j hker
  by_contra hij
  let g : E3 →ₗ[ℝ] ℝ := normalL v 0
  let Lt : Fin m → E3 →ₗ[ℝ] ℝ := fun j => normalL v j.succ
  have hdim3 : Module.finrank ℝ E3 = 2 + 1 := by
    rw [finrank_euclideanSpace_fin]
  have hg : g ≠ 0 := normalL_ne_zero hv' 0
  have hWdim : Module.finrank ℝ (LinearMap.ker g) = 2 :=
    finrank_ker_eq_of_finrank_eq_succ (V := E3) hg hdim3
  have hres_i_ne : restrictKer g Lt i ≠ 0 := by
    simpa [g, Lt] using normalL_restrict_tail_ne_zero C v hv hv' hCinj i
  have hker_res_i_dim :
      Module.finrank ℝ (LinearMap.ker (restrictKer g Lt i)) = 1 :=
    finrank_ker_eq_of_finrank_eq_succ (V := LinearMap.ker g) hres_i_ne hWdim
  haveI : Nontrivial (LinearMap.ker (restrictKer g Lt i)) :=
    Module.nontrivial_of_finrank_eq_succ hker_res_i_dim
  obtain ⟨z, hz0⟩ := exists_ne (0 : LinearMap.ker (restrictKer g Lt i))
  let x : E3 := (z : LinearMap.ker g)
  have hx0 : x ≠ 0 := by
    intro hx
    apply hz0
    apply Subtype.ext
    apply Subtype.ext
    exact hx
  have hxg : g x = 0 := by
    exact (z : LinearMap.ker g).property
  have hxi : Lt i x = 0 := by
    have hzmem : restrictKer g Lt i (z : LinearMap.ker g) = 0 := z.property
    change Lt i (↑(z : LinearMap.ker g) : E3) = 0 at hzmem
    change Lt i (↑(z : LinearMap.ker g) : E3) = 0
    exact hzmem
  have hxj : Lt j x = 0 := by
    have hker' : LinearMap.ker (restrictKer g Lt i) = LinearMap.ker (restrictKer g Lt j) := by
      simpa [g, Lt] using hker
    have hzmem_i : (z : LinearMap.ker g) ∈ LinearMap.ker (restrictKer g Lt i) := z.property
    have hzmem_j : (z : LinearMap.ker g) ∈ LinearMap.ker (restrictKer g Lt j) := by
      rw [← hker']
      exact hzmem_i
    have hzmem_j_eq : restrictKer g Lt j (z : LinearMap.ker g) = 0 := hzmem_j
    change Lt j (↑(z : LinearMap.ker g) : E3) = 0 at hzmem_j_eq
    change Lt j (↑(z : LinearMap.ker g) : E3) = 0
    exact hzmem_j_eq
  let u : E3 := (‖x‖)⁻¹ • x
  have hu_norm : ‖u‖ = 1 := by
    simpa [u] using norm_inv_norm_smul_eq_one hx0
  have hu : u ∈ Metric.sphere (0 : E3) 1 := by
    rw [mem_sphere_zero_iff_norm]
    exact hu_norm
  have hnegu : -u ∈ Metric.sphere (0 : E3) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_neg]
    exact hu_norm
  have hug : g u = 0 := by
    simp [u, hxg]
  have hui : Lt i u = 0 := by
    simp [u, hxi]
  have huj : Lt j u = 0 := by
    simp [u, hxj]
  have hpair_subset_of_eval_zero :
      ∀ a : Fin (m + 1), normalL v a u = 0 → {u, -u} ⊆ C a := by
    intro a ha y hy
    rw [hv a]
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · refine ⟨hu, ?_⟩
      change normalL v a u = 0
      exact ha
    · refine ⟨hnegu, ?_⟩
      change normalL v a (-u) = 0
      rw [map_neg, ha, neg_zero]
  have hsub0 : {u, -u} ⊆ C (0 : Fin (m + 1)) := by
    exact hpair_subset_of_eval_zero 0 (by simpa [g] using hug)
  have hsubi : {u, -u} ⊆ C i.succ := by
    exact hpair_subset_of_eval_zero i.succ (by simpa [Lt] using hui)
  have hsubj : {u, -u} ⊆ C j.succ := by
    exact hpair_subset_of_eval_zero j.succ (by simpa [Lt] using huj)
  let F : Finset (Fin (m + 1)) := Finset.univ.filter fun a => {u, -u} ⊆ C a
  have h0F : (0 : Fin (m + 1)) ∈ F := by
    simp [F, hsub0]
  have hiF : i.succ ∈ F := by
    simp [F, hsubi]
  have hjF : j.succ ∈ F := by
    simp [F, hsubj]
  have hsucc_ne : i.succ ≠ j.succ := by
    intro hs
    exact hij ((Fin.succ_injective m) hs)
  have htriple_subset : ({(0 : Fin (m + 1)), i.succ, j.succ} : Finset (Fin (m + 1))) ⊆ F := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact h0F
    · exact hiF
    · exact hjF
  have htriple_card :
      ({(0 : Fin (m + 1)), i.succ, j.succ} : Finset (Fin (m + 1))).card = 3 := by
    have h0_not_mem : (0 : Fin (m + 1)) ∉ ({i.succ, j.succ} : Finset (Fin (m + 1))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor
      · intro h
        exact (Fin.succ_ne_zero i) h.symm
      · intro h
        exact (Fin.succ_ne_zero j) h.symm
    have hi_not_mem : i.succ ∉ ({j.succ} : Finset (Fin (m + 1))) := by
      simp [hsucc_ne]
    rw [Finset.card_insert_of_notMem h0_not_mem, Finset.card_insert_of_notMem hi_not_mem]
    simp
  have hcard_ge : 3 ≤ F.card := by
    rw [← htriple_card]
    exact Finset.card_le_card htriple_subset
  have hcard_le : F.card ≤ 2 := by
    simpa [F] using hT₂ u hu (-u) hnegu
  omega

lemma normal_topes_card {n : ℕ} (hn : 0 < n)
    (C : Fin n → Set E3) (v : Fin n → E3)
    (hv : ∀ i, C i = Metric.sphere 0 1 ∩ {x : E3 | ⟪v i, x⟫_ℝ = 0})
    (hv' : ∀ i, v i ≠ 0) (hCinj : Function.Injective C)
    (hT₂ : ∀ᵉ (x ∈ Metric.sphere (0 : E3) 1) (y ∈ Metric.sphere (0 : E3) 1),
      (Finset.univ.filter (fun i => {x, y} ⊆ (C i))).card ≤ 2) :
    (topes (normalL v)).card = n^2 - n + 2 := by
  classical
  induction n with
  | zero =>
      exact False.elim (Nat.not_lt_zero _ hn)
  | succ n ih =>
      cases n with
      | zero =>
          have hcard := topes_unique_card (ι := Fin 1) (E := E3) (L := normalL v)
            (normalL_ne_zero hv' default)
          simpa using hcard
      | succ k =>
          let g : E3 →ₗ[ℝ] ℝ := normalL v 0
          let Lt : Fin (k + 1) → E3 →ₗ[ℝ] ℝ := fun i => normalL v i.succ
          let Ctail : Fin (k + 1) → Set E3 := fun i => C i.succ
          let vtail : Fin (k + 1) → E3 := fun i => v i.succ
          have hv_tail :
              ∀ i, Ctail i = Metric.sphere 0 1 ∩ {x : E3 | ⟪vtail i, x⟫_ℝ = 0} := by
            intro i
            simpa [Ctail, vtail] using hv i.succ
          have hv'_tail : ∀ i, vtail i ≠ 0 := by
            intro i
            exact hv' i.succ
          have hCinj_tail : Function.Injective Ctail := by
            intro i j hij
            exact (Fin.succ_injective (k + 1)) (hCinj hij)
          have hT₂_tail :
              ∀ᵉ (x ∈ Metric.sphere (0 : E3) 1) (y ∈ Metric.sphere (0 : E3) 1),
                (Finset.univ.filter (fun i => {x, y} ⊆ (Ctail i))).card ≤ 2 := by
            intro x hx y hy
            let Ft : Finset (Fin (k + 1)) :=
              Finset.univ.filter fun i => {x, y} ⊆ Ctail i
            let Fo : Finset (Fin (Nat.succ (Nat.succ k))) :=
              Finset.univ.filter fun i => {x, y} ⊆ C i
            have himage_subset : Ft.image Fin.succ ⊆ Fo := by
              intro a ha
              rcases Finset.mem_image.mp ha with ⟨b, hb, rfl⟩
              simp [Ft, Fo, Ctail] at hb ⊢
              exact hb
            have hcard_image : (Ft.image Fin.succ).card = Ft.card := by
              rw [Finset.card_image_of_injective Ft (Fin.succ_injective (k + 1))]
            have hle : Ft.card ≤ Fo.card := by
              rw [← hcard_image]
              exact Finset.card_le_card himage_subset
            have horig : Fo.card ≤ 2 := by
              simpa [Fo] using hT₂ x hx y hy
            simpa [Ft] using hle.trans horig
          have htail_card : (topes Lt).card = (k + 1)^2 - (k + 1) + 2 := by
            have h := ih (Nat.succ_pos k) Ctail vtail hv_tail hv'_tail hCinj_tail hT₂_tail
            exact h
          have hg : g ≠ 0 := normalL_ne_zero hv' 0
          have hdim3 : Module.finrank ℝ E3 = 2 + 1 := by
            rw [finrank_euclideanSpace_fin]
          have hWdim : Module.finrank ℝ (LinearMap.ker g) = 2 :=
            finrank_ker_eq_of_finrank_eq_succ (V := E3) hg hdim3
          have hres_nonzero : ∀ i, restrictKer g Lt i ≠ 0 := by
            intro i
            simpa [g, Lt] using normalL_restrict_tail_ne_zero C v hv hv' hCinj i
          have hres_kerinj :
              Function.Injective fun i : Fin (k + 1) => LinearMap.ker (restrictKer g Lt i) := by
            simpa [g, Lt] using normalL_restrict_tail_kernel_injective C v hv hv' hCinj hT₂
          have hres_card : (topes (restrictKer g Lt)).card = 2 * (k + 1) := by
            haveI : Nontrivial (LinearMap.ker g) :=
              Module.nontrivial_of_finrank_eq_succ hWdim
            have hplane := topes_plane_card (E := LinearMap.ker g) (L := restrictKer g Lt)
              hWdim hres_nonzero hres_kerinj
            simpa using hplane
          calc
            (topes (normalL v)).card
                = (topes (consL g Lt)).card := by
                    simpa [g, Lt] using topes_fin_succ_card_eq (normalL v)
            _ = (topes Lt).card + (topes (restrictKer g Lt)).card :=
                    topes_cons_card_eq (g := g) (L := Lt) hg
            _ = ((k + 1)^2 - (k + 1) + 2) + 2 * (k + 1) := by
                    rw [htail_card, hres_card]
            _ = (Nat.succ (Nat.succ k))^2 - Nat.succ (Nat.succ k) + 2 := by
                    norm_num [Nat.succ_eq_add_one]
                    ring_nf
                    omega

lemma regions_ncard_eq_topes_card {n : ℕ} (v : Fin n → E3)
    (IsRegion : Set E3 → Prop)
    (IsRegion_def : ∀ R, IsRegion R ↔ R.Nonempty ∧ ∃ sign : Fin n → SignType,
      (∀ i, sign i ≠ 0) ∧
      R = Metric.sphere 0 1 ∩ {x : E3 | ∀ i, signHom ⟪v i, x⟫_ℝ = sign i}) :
    {R | IsRegion R}.ncard = (topes (normalL v)).card := by
  classical
  let cell : (Fin n → SignType) → Set E3 := fun sign =>
    Metric.sphere 0 1 ∩ {x : E3 | ∀ i, signHom ⟪v i, x⟫_ℝ = sign i}
  have cell_nonempty_of_tope :
      ∀ {sign : Fin n → SignType}, sign ∈ topes (normalL v) → (cell sign).Nonempty := by
    intro sign hsign
    rw [mem_topes] at hsign
    rcases hsign with ⟨hsnz, x, hx0, hxsign⟩
    let u : E3 := (‖x‖)⁻¹ • x
    have hu_norm : ‖u‖ = 1 := by
      simpa [u] using norm_inv_norm_smul_eq_one hx0
    refine ⟨u, ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm]
      exact hu_norm
    · intro i
      have hpos : 0 < (‖x‖)⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hx0)
      have huval : normalL v i u = (‖x‖)⁻¹ * normalL v i x := by
        simp [u]
      calc
        signHom ⟪v i, u⟫_ℝ = signHom (normalL v i u) := rfl
        _ = signHom ((‖x‖)⁻¹ * normalL v i x) := by rw [huval]
        _ = sign i := by
            change SignType.sign ((‖x‖)⁻¹ * normalL v i x) = sign i
            rw [sign_mul, sign_pos hpos, one_mul]
            exact congrFun hxsign i
  let Tset : Set (Fin n → SignType) := {sign | sign ∈ topes (normalL v)}
  let Rset : Set (Set E3) := {R | IsRegion R}
  let toRegion : Tset → Rset := fun sign =>
    ⟨cell sign.1, by
      change IsRegion (cell sign.1)
      rw [IsRegion_def]
      have hmem : sign.1 ∈ topes (normalL v) := sign.2
      have hsnz : ∀ i, sign.1 i ≠ 0 := (mem_topes.mp hmem).1
      exact ⟨cell_nonempty_of_tope hmem, sign.1, hsnz, rfl⟩⟩
  have htoRegion_inj : Function.Injective toRegion := by
    intro s t hst
    apply Subtype.ext
    ext i
    have hcell : cell s.1 = cell t.1 := congrArg Subtype.val hst
    rcases cell_nonempty_of_tope s.2 with ⟨x, hx⟩
    have hxt : x ∈ cell t.1 := by
      simpa [hcell] using hx
    exact (hx.2 i).symm.trans (hxt.2 i)
  have htoRegion_surj : Function.Surjective toRegion := by
    intro R
    have hR : IsRegion R.1 := R.2
    rw [IsRegion_def] at hR
    rcases hR with ⟨hRne, sign, hsnz, hReq⟩
    have hsign_topes : sign ∈ topes (normalL v) := by
      rw [mem_topes]
      rcases hRne with ⟨x, hxR⟩
      have hxcell : x ∈ cell sign := by
        simpa [cell, hReq] using hxR
      have hxsphere : x ∈ Metric.sphere (0 : E3) 1 := hxcell.1
      have hxnorm : ‖x‖ = 1 := by
        rwa [mem_sphere_zero_iff_norm] at hxsphere
      have hx0 : x ≠ 0 := by
        intro hx0
        simp [hx0] at hxnorm
      refine ⟨hsnz, x, hx0, ?_⟩
      ext i
      exact hxcell.2 i
    refine ⟨⟨sign, hsign_topes⟩, ?_⟩
    apply Subtype.ext
    exact hReq.symm
  let e : Tset ≃ Rset := Equiv.ofBijective toRegion ⟨htoRegion_inj, htoRegion_surj⟩
  calc
    {R | IsRegion R}.ncard = Tset.ncard := by
      exact (Set.ncard_congr' e.symm)
    _ = (topes (normalL v)).card := by
      simp [Tset, Set.ncard_coe_finset]

end Putnam1964B4

/--
$n$ great circles on the sphere are in general position (in other words at most two circles pass through any two points on the sphere). How many regions do they divide the sphere into?
-/
theorem putnam_1964_b4
    {n : ℕ} (hn : 0 < n)
    -- `C` is a collection of `n` great circles on the sphere, i.e a collection of sets
    (C : Fin n → Set (EuclideanSpace ℝ (Fin 3)))
    --together with a collection of `n` normal vectors `v`
    (v : Fin n → EuclideanSpace ℝ (Fin 3))
    -- A great circle `C` is the intersection of a plane `{x | x · v = 0}` with `S`
    (hv : ∀ i, C i = Metric.sphere 0 1 ∩ {x : EuclideanSpace ℝ (Fin 3) | ⟪v i, x⟫_ℝ = 0 })
    --all the `v_i`'s are non-zero
    (hv' : ∀ i, v i ≠ 0)
    (hCinj : Function.Injective C)
    -- The circles in `C` are in general position
    (hT₂ : ∀ᵉ (x ∈ Metric.sphere 0 1) (y ∈ Metric.sphere 0 1),
      (Finset.univ.filter (fun i => {x, y} ⊆ (C i))).card ≤ 2)
    -- The predicate that a set `R ⊆ ℝ³` is a region bounded by the collection of circles
    (IsRegion : Set (EuclideanSpace ℝ (Fin 3)) → Prop)
    -- We can determine the points `x` in such a region by looking at the sign of their dot product
    -- with `n i` for `i : Fin n`
    (IsRegion_def : ∀ R, IsRegion R ↔ R.Nonempty ∧ ∃ sign : Fin n → SignType, (∀ i, sign i ≠ 0) ∧
      R = Metric.sphere 0 1 ∩ {x : EuclideanSpace ℝ (Fin 3) | ∀ i, signHom ⟪v i, x⟫_ℝ = sign i}) :
    {R | IsRegion R}.ncard = putnam_1964_b4_solution n :=
by
  calc
    {R | IsRegion R}.ncard =
        (Putnam1964B4.topes (Putnam1964B4.normalL v)).card :=
          Putnam1964B4.regions_ncard_eq_topes_card v IsRegion IsRegion_def
    _ = n^2 - n + 2 :=
          Putnam1964B4.normal_topes_card hn C v hv hv' hCinj hT₂
    _ = putnam_1964_b4_solution n := rfl
