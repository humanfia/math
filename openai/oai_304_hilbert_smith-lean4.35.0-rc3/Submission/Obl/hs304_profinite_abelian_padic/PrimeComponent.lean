import Mathlib

/-!
A nontrivial profinite group has a nontrivial element whose images in all finite
quotients have prime-power order. We construct it using compact intersections of
sets of powers; commutativity is not needed.
-/

namespace Submission.Obl.hs304_profinite_abelian_padic

open scoped Topology

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]

/-- Open normal subgroups separate a nonidentity element from the identity. -/
theorem exists_openNormalSubgroup_not_mem [CompactSpace K] [T1Space K]
    [TotallyDisconnectedSpace K] {x : K} (hx : x ≠ 1) :
    ∃ U : OpenNormalSubgroup K, x ∉ U := by
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isClosed_singleton (x := x)).isOpen_compl (show 1 ∈ ({x}ᶜ : Set K) by simpa using hx.symm)
  exact ⟨U, fun hxU => hU hxU rfl⟩

/-- A prime-order element of a quotient has a lift admitting roots of all orders
coprime to that prime. -/
theorem exists_coprime_roots_lift [CompactSpace K] [T2Space K]
    {F : Type*} [Group F] [TopologicalSpace F] [T2Space F]
    (f : K →* F) (hf : Continuous f) (hs : Function.Surjective f)
    (p : ℕ) (q : F) (hq : orderOf q = p) :
    ∃ y : K, f y = q ∧ ∀ m : ℕ, p.Coprime m → ∃ z : K, z ^ m = y := by
  classical
  let I := {m : ℕ // p.Coprime m}
  have : Nonempty I := ⟨⟨1, Nat.coprime_one_right p⟩⟩
  let S : I → Set K := fun m => f ⁻¹' {q} ∩ Set.range (fun z : K => z ^ (m : ℕ))
  have hclosed (m : I) : IsClosed (S m) :=
    (isClosed_singleton.preimage hf).inter
      (isCompact_range (continuous_id.pow (m : ℕ))).isClosed
  have hnonempty (m : I) : (S m).Nonempty := by
    obtain ⟨n, hn⟩ := exists_pow_eq_self_of_coprime (x := q) (by simpa [hq] using m.2.symm)
    obtain ⟨z, hz⟩ := hs (q ^ n)
    refine ⟨z ^ (m : ℕ), ?_, ⟨z, rfl⟩⟩
    change f (z ^ (m : ℕ)) = q
    simpa only [map_pow, hz, ← pow_mul, Nat.mul_comm] using hn
  have hdir : Directed (· ⊇ ·) S := by
    intro m n
    refine ⟨⟨m * n, m.2.mul_right n.2⟩, ?_, ?_⟩
    · rintro y ⟨hy, z, rfl⟩
      exact ⟨hy, z ^ (n : ℕ), by simp only [← pow_mul, Nat.mul_comm]⟩
    · rintro y ⟨hy, z, rfl⟩
      exact ⟨hy, z ^ (m : ℕ), by simp only [← pow_mul]⟩
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S
    hdir hnonempty (fun m => (hclosed m).isCompact) hclosed
  have hy' : ∀ m, y ∈ S m := Set.mem_iInter.mp hy
  exact ⟨y, (hy' ⟨1, Nat.coprime_one_right p⟩).1,
    fun m hm => (hy' ⟨m, hm⟩).2⟩

/-- Some prime component of a nontrivial profinite group is nontrivial. -/
theorem exists_nontrivial_coprime_roots [CompactSpace K] [T2Space K]
    [TotallyDisconnectedSpace K] [Nontrivial K] :
    ∃ p : ℕ, p.Prime ∧ ∃ y : K, y ≠ 1 ∧
      ∀ m : ℕ, p.Coprime m → ∃ z : K, z ^ m = y := by
  obtain ⟨x, hx⟩ := exists_ne (1 : K)
  obtain ⟨U, hU⟩ := exists_openNormalSubgroup_not_mem hx
  let : DiscreteTopology (K ⧸ U.toSubgroup) :=
    (QuotientGroup.discreteTopology_iff).mpr U.isOpen
  let : Finite (K ⧸ U.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen U.toSubgroup U.isOpen
  let f : K →* K ⧸ U.toSubgroup := QuotientGroup.mk' U.toSubgroup
  have hfx : f x ≠ 1 := by
    exact fun h => hU ((QuotientGroup.eq_one_iff x).mp h)
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd
    (show orderOf (f x) ≠ 1 from fun h => hfx (orderOf_eq_one_iff.mp h))
  let q := (f x) ^ (orderOf (f x) / p)
  have hq : orderOf q = p := orderOf_pow_orderOf_div (orderOf_pos (f x)).ne' hpdvd
  obtain ⟨y, hy, hroots⟩ := exists_coprime_roots_lift f QuotientGroup.continuous_mk
    (QuotientGroup.mk'_surjective _) p q hq
  refine ⟨p, hp, y, ?_, hroots⟩
  intro hyone
  have : q = 1 := by simpa [hyone] using hy.symm
  have : p = 1 := by simpa [this] using hq.symm
  exact hp.ne_one this

/-- Root divisibility away from `p` forces prime-power order in every finite
quotient of the group. -/
theorem exists_prime_pow_mem [CompactSpace K] {p : ℕ} (hp : p.Prime)
    {y : K} (hy : ∀ m : ℕ, p.Coprime m → ∃ z : K, z ^ m = y)
    (U : OpenNormalSubgroup K) : ∃ k : ℕ, y ^ (p ^ k) ∈ U := by
  let : Finite (K ⧸ U.toSubgroup) := Subgroup.quotient_finite_of_isOpen U.toSubgroup U.isOpen
  obtain ⟨k, m, hm, hN⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (Nat.card_pos (α := K ⧸ U.toSubgroup)).ne' p hp.ne_one
  obtain ⟨z, rfl⟩ := hy m (hp.coprime_iff_not_dvd.mpr hm)
  refine ⟨k, ?_⟩
  change (z ^ m) ^ (p ^ k) ∈ U.toSubgroup
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, QuotientGroup.mk_pow,
    ← pow_mul, Nat.mul_comm m, ← hN]
  exact pow_card_eq_one'

end Submission.Obl.hs304_profinite_abelian_padic
