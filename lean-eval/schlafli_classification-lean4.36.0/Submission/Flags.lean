import ChallengeDeps

noncomputable section

namespace Submission.Flags

/-- A maximal vertex-subset chain, recorded by its rank-sized faces. -/
structure VertexFlag (α : Type*) [Fintype α] (n : ℕ) where
  face : Fin n → Finset α
  card_face : ∀ k, (face k).card = k.val + 1
  mono_face : Monotone face
  card_type : Fintype.card α = n + 1

/-- The stage at which a vertex enters a vertex flag. The one vertex outside
the largest recorded face has rank `n`. -/
noncomputable def VertexFlag.rank {α : Type*} [Fintype α] {n : ℕ}
    (F : VertexFlag α n) (a : α) : ℕ := by
  classical
  exact (Finset.univ.filter fun k : Fin n => a ∉ F.face k).card

theorem VertexFlag.rank_le_iff_mem {α : Type*} [Fintype α] {n : ℕ}
    (F : VertexFlag α n) (a : α) (k : Fin n) :
    F.rank a ≤ k.val ↔ a ∈ F.face k := by
  classical
  constructor
  · intro hrank
    by_contra ha
    have hsubset :
        Finset.Iic k ⊆
          Finset.univ.filter (fun j : Fin n => a ∉ F.face j) := by
      intro j hj
      simp only [Finset.mem_Iic] at hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro haj
      exact ha (F.mono_face hj haj)
    have hcard := Finset.card_le_card hsubset
    simp only [Fin.card_Iic] at hcard
    change k.val + 1 ≤ F.rank a at hcard
    omega
  · intro ha
    have hsubset :
        Finset.univ.filter (fun j : Fin n => a ∉ F.face j) ⊆
          Finset.Iio k := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_Iio]
      by_contra hjk
      exact hj (F.mono_face (not_lt.mp hjk) ha)
    change
      (Finset.univ.filter (fun j : Fin n => a ∉ F.face j)).card ≤
        k.val
    calc
      _ ≤ (Finset.Iio k).card := Finset.card_le_card hsubset
      _ = k.val := Fin.card_Iio k

theorem VertexFlag.rank_lt_succ {α : Type*} [Fintype α] {n : ℕ}
    (F : VertexFlag α n) (a : α) :
    F.rank a < n + 1 := by
  classical
  apply Nat.lt_succ_of_le
  change
    (Finset.univ.filter (fun k : Fin n => a ∉ F.face k)).card ≤ n
  calc
    _ ≤ (Finset.univ : Finset (Fin n)).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    _ = n := by simp

/-- Vertex rank as an element of the standard finite index type. -/
noncomputable def VertexFlag.rankFin {α : Type*} [Fintype α] {n : ℕ}
    (F : VertexFlag α n) (a : α) : Fin (n + 1) :=
  ⟨F.rank a, F.rank_lt_succ a⟩

theorem VertexFlag.rankFin_injective {α : Type*} [Fintype α] {n : ℕ}
    (F : VertexFlag α n) :
    Function.Injective F.rankFin := by
  classical
  intro a b hab
  have hrank : F.rank a = F.rank b :=
    congr_arg Fin.val hab
  by_cases hn : n = 0
  · have hcard :
        (Finset.univ : Finset α).card ≤ 1 := by
      rw [Finset.card_univ, F.card_type, hn]
    exact
      (Finset.card_le_one.1 hcard) a (Finset.mem_univ a) b
        (Finset.mem_univ b)
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    let r := F.rank a
    have hra : F.rank a = r := rfl
    have hrb : F.rank b = r := by
      exact hrank.symm.trans hra
    have hrle : r ≤ n :=
      Nat.le_of_lt_succ (F.rank_lt_succ a)
    by_cases hrzero : r = 0
    · let k0 : Fin n := ⟨0, hnpos⟩
      have ha0 : a ∈ F.face k0 := by
        apply (F.rank_le_iff_mem a k0).1
        rw [hra, hrzero]
      have hb0 : b ∈ F.face k0 := by
        apply (F.rank_le_iff_mem b k0).1
        rw [hrb, hrzero]
      have hcard : (F.face k0).card ≤ 1 := by
        rw [F.card_face k0]
      exact (Finset.card_le_one.1 hcard) a ha0 b hb0
    · by_cases hrn : r = n
      · let klast : Fin n := ⟨n - 1, by omega⟩
        have ha_last : a ∉ F.face klast := by
          intro ha
          have hle := (F.rank_le_iff_mem a klast).2 ha
          rw [hra, hrn] at hle
          dsimp [klast] at hle
          omega
        have hb_last : b ∉ F.face klast := by
          intro hb
          have hle := (F.rank_le_iff_mem b klast).2 hb
          rw [hrb, hrn] at hle
          dsimp [klast] at hle
          omega
        have hcard :
            ((Finset.univ : Finset α) \ F.face klast).card = 1 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
            Finset.card_univ, F.card_type, F.card_face klast]
          dsimp [klast]
          omega
        apply
          (Finset.card_le_one.1 hcard.le) a
            (Finset.mem_sdiff.2 ⟨Finset.mem_univ a, ha_last⟩) b
            (Finset.mem_sdiff.2 ⟨Finset.mem_univ b, hb_last⟩)
      · have hrpos : 0 < r := Nat.pos_of_ne_zero hrzero
        have hrlt : r < n := lt_of_le_of_ne hrle hrn
        let kprev : Fin n := ⟨r - 1, by omega⟩
        let kcur : Fin n := ⟨r, hrlt⟩
        have hk : kprev ≤ kcur := by
          simp only [kprev, kcur, Fin.mk_le_mk]
          omega
        have ha_cur : a ∈ F.face kcur := by
          apply (F.rank_le_iff_mem a kcur).1
          rw [hra]
        have hb_cur : b ∈ F.face kcur := by
          apply (F.rank_le_iff_mem b kcur).1
          rw [hrb]
        have ha_prev : a ∉ F.face kprev := by
          intro ha
          have hle := (F.rank_le_iff_mem a kprev).2 ha
          rw [hra] at hle
          dsimp [kprev] at hle
          omega
        have hb_prev : b ∉ F.face kprev := by
          intro hb
          have hle := (F.rank_le_iff_mem b kprev).2 hb
          rw [hrb] at hle
          dsimp [kprev] at hle
          omega
        have hcard :
            (F.face kcur \ F.face kprev).card = 1 := by
          rw [Finset.card_sdiff_of_subset (F.mono_face hk),
            F.card_face kcur, F.card_face kprev]
          dsimp [kcur, kprev]
          omega
        apply
          (Finset.card_le_one.1 hcard.le) a
            (Finset.mem_sdiff.2 ⟨ha_cur, ha_prev⟩) b
            (Finset.mem_sdiff.2 ⟨hb_cur, hb_prev⟩)

/-- Vertex rank is a canonical enumeration of the vertices in a flag. -/
noncomputable def VertexFlag.rankEquiv {α : Type*} [Fintype α] {n : ℕ}
    (F : VertexFlag α n) :
    α ≃ Fin (n + 1) := by
  apply Equiv.ofBijective F.rankFin
  apply (Fintype.bijective_iff_injective_and_card F.rankFin).2
  constructor
  · exact F.rankFin_injective
  · rw [F.card_type]
    simp

/-- The permutation carrying one vertex flag to another, obtained by matching
vertices of equal rank. -/
noncomputable def VertexFlag.perm {α : Type*} [Fintype α] {n : ℕ}
    (F G : VertexFlag α n) :
    Equiv.Perm α :=
  F.rankEquiv.trans G.rankEquiv.symm

@[simp]
theorem VertexFlag.rankFin_perm {α : Type*} [Fintype α] {n : ℕ}
    (F G : VertexFlag α n) (a : α) :
    G.rankFin (F.perm G a) = F.rankFin a := by
  change
    G.rankEquiv (G.rankEquiv.symm (F.rankEquiv a)) =
      F.rankEquiv a
  simp

/-- The canonical rank-matching permutation carries every face of one
vertex flag to the corresponding face of the other. -/
theorem VertexFlag.map_face_perm {α : Type*} [Fintype α] {n : ℕ}
    (F G : VertexFlag α n) (k : Fin n) :
    (F.face k).map (F.perm G).toEmbedding = G.face k := by
  classical
  ext b
  constructor
  · intro hb
    rcases Finset.mem_map.1 hb with ⟨a, ha, hab⟩
    subst b
    apply (G.rank_le_iff_mem (F.perm G a) k).1
    have hrank := congr_arg Fin.val (F.rankFin_perm G a)
    change G.rank (F.perm G a) = F.rank a at hrank
    rw [hrank]
    exact (F.rank_le_iff_mem a k).2 ha
  · intro hb
    let a := (F.perm G).symm b
    have hrank := congr_arg Fin.val (F.rankFin_perm G a)
    change G.rank (F.perm G a) = F.rank a at hrank
    have hperm : F.perm G a = b := by
      simp [a]
    have ha : a ∈ F.face k := by
      apply (F.rank_le_iff_mem a k).1
      rw [← hrank, hperm]
      exact (G.rank_le_iff_mem b k).2 hb
    exact Finset.mem_map.2 ⟨a, ha, hperm⟩

end Submission.Flags
