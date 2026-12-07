import Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalKernels

/-! The actual two-hole fillings of each raw kernel are precisely the
maximal linked-page enlargements of the simultaneous chord construction. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalKernels
open Filter Topology PairChoice RawAssembly PhysicalSurgerySystem Set Metric LinkedSpines PageHeights DrilledPages
open SixSpatialEdges PhysicalPageCoordinates TypeIISurface PageRadial
open Submission.Lib.TetrahedronIntegral
open scoped Manifold ContDiff
noncomputable section

def index (i : Fin 4) : LeafColor → Fin 3 :=
  if i.val ≤ 1 then fun | .mark => 1 | .peg => 2 | .tunnel => 0
  else if i = 2 then fun | .mark => 0 | .peg => 1 | .tunnel => 2
  else fun | .mark => 1 | .peg => 2 | .tunnel => 0

def incidence (i : Fin 4) (c : LeafColor) := leaf i (index i c)
def opposite (i : Fin 4) (c : LeafColor) := owner (other (incidence i c))

theorem opposite_ne (i : Fin 4) (c : LeafColor) : opposite i c ≠ i := by
  fin_cases i <;> cases c <;> decide

theorem injective_opposite (i : Fin 4) : Function.Injective (opposite i) := by
  intro c d h
  fin_cases i <;> cases c <;> cases d <;> first | rfl | contradiction

theorem neighbor_exists (i j : Fin 4) (h : i ≠ j) : ∃ c, opposite i c = j := by
  fin_cases i <;> fin_cases j <;> first | exact ⟨.mark,rfl⟩ | exact ⟨.peg,rfl⟩ | exact ⟨.tunnel,rfl⟩ | exact (h rfl).elim

private theorem leaf_inj : ∀ i : Fin 4, Function.Injective (leaf i) := by decide

private theorem selected (i : Fin 4) (j : Fin 3) (R : ℝ) (r : Fin 3 → ℝ) (x : E) :
    x ∈ piece i R r (fun m ↦ decide (m ≠ leaf i j)) ↔ x 3 ∈ Icc 0 1 ∧ ‖keep false x‖ ≤ R ∧
      r j ≤ ‖keep (leaf i j).1 (x-physical i j)‖ := by
  constructor
  · exact fun h ↦ ⟨h.1,h.2.1,h.2.2 j (by simp)⟩
  · rintro ⟨ht,hx,h⟩
    refine ⟨ht,hx,?_⟩
    intro k he
    have hk : k = j := leaf_inj i (by simpa using he)
    exact hk.symm ▸ h

private def leftC : TypeIPush.V := WithLp.toLp 2 (-1,0)
private def rightC : TypeIPush.V := WithLp.toLp 2 (1,0)
private def center (i : Fin 4) : LeafColor → TypeIPush.V :=
  if i.val ≤ 1 then fun | .mark => 0 | .peg => rightC | .tunnel => leftC
  else fun | .mark => mark | .peg => peg | .tunnel => 0

private theorem at_center (i : Fin 4) (c : LeafColor) :
    physical i (index i c) = coordinates (0,center i c) := by
  fin_cases i <;> cases c <;> ext j <;> fin_cases j <;> rfl

variable (S : PhysicalSurgerySystem.System)

theorem valid_fill (i : Fin 4) (c : LeafColor) (z : P) :
    coordinates z ∈ piece i (radius S.stationary S.moving i) (radii S.stationary S.moving i)
      (fun m ↦ decide (m ≠ incidence i c)) ↔ z ∈ (localKernel S i).enlarged c := by
  rw [incidence,selected,at_center,keep_sub_norm,keep_norm]
  have ht : coordinates z 3 = z.1 := rfl
  rw [ht]
  fin_cases i <;> cases c <;>
    simp [localKernel,static,moving,StaticDeletions.Family.coloredRooms,CoherentDeletions.Motion.coloredRooms,
      StaticDeletions.Family.filledExcept,CoherentDeletions.Motion.filledExcept,StaticDeletions.Family.slab,
      CoherentDeletions.Motion.carrier,StaticDeletions.Family.radius,CoherentDeletions.Motion.radius,
      StaticDeletions.Family.clearance,CoherentDeletions.Motion.clearance,
      PhysicalSurgerySystem.radius,radii,movingRadii,index,center,leaf,leftC,rightC,and_assoc]

theorem enlarged_eq (i : Fin 4) (c : LeafColor) :
    (placed S i).enlarged c = S.disk.chart i '' piece i (radius S.stationary S.moving i)
      (radii S.stationary S.moving i) (fun m ↦ decide (m ≠ incidence i c)) := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨coordinates x,(valid_fill S i c x).mpr hx,rfl⟩
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨x,rfl⟩ := coordinates.surjective u
    exact ⟨x,(valid_fill S i c x).mp hu,rfl⟩

private theorem unique_edge : ∀ a b : Leaf, owner a = owner b →
    owner (other a) = owner (other b) → a = b := by decide

theorem enlarged_disjoint {i j : Fin 4} {c d : LeafColor}
    (hi : opposite i c = j) (hj : opposite j d = i) :
    Disjoint ((placed S i).enlarged c) ((placed S j).enlarged d) := by
  have hij : i ≠ j := hi ▸ (opposite_ne i c).symm
  rw [enlarged_eq,enlarged_eq]
  apply S.disk.separate _ _ hij
  intro l hl hr
  have hc : l = incidence i c := unique_edge _ _ (hl.trans (owner_leaf i _).symm) (hr.trans hi.symm)
  have hd : other l = incidence j d := unique_edge _ _ (hr.trans (owner_leaf j _).symm) (by
    change owner (other (other l)) = opposite j d
    rw [hj]
    rcases l with ⟨b,e⟩; simpa [other] using hl)
  simp [hc,← hd]

def neighbor (i : Fin 4) (c : LeafColor) : Set E := S.disk.room (opposite i c)

theorem neighbor_disjoint (i : Fin 4) (c : LeafColor) :
    Disjoint (neighbor S i c) ((placed S i).enlarged c) := by
  obtain ⟨d,hd⟩ := neighbor_exists (opposite i c) i (opposite_ne i c)
  have ha := enlarged_disjoint S (i := i) (c := c) rfl hd
  apply ha.symm.mono_left
  rw [neighbor,← body_eq]
  exact (placed S _).inside d

/-- The flags are locally constant on both the active collars and the
single-switch images of the entire opposite bare room. -/
structure Selection where
  flags : Fin 4 → Flags E
  germ : ∀ i c x, x ∈ (placed S i).demand c ∪ (placed S i).read '' neighbor S i c →
    (flags i).val =ᶠ[nhds x] fun _ ↦ c.bits

theorem exists_selection : Nonempty (Selection S) := by
  have h (i : Fin 4) := (placed S i).flags (neighbor S i) (fun c ↦ S.disk.compact_room _)
    (fun c d h ↦ S.disk.rooms_disjoint _ _ ((injective_opposite i).ne h)) (neighbor_disjoint S i)
  choose F hF using h
  exact ⟨⟨F,hF⟩⟩

namespace Selection
variable {S} (F : Selection S)

theorem demand (i : Fin 4) (c : LeafColor) (x : E) (hx : x ∈ (placed S i).demand c) :
    (F.flags i).val x = c.bits := (F.germ i c x (Or.inl hx)).self_of_nhds

theorem saturated (i : Fin 4) (c : LeafColor) (x : E) (hx : x ∈ neighbor S i c) :
    (F.flags i).val ((placed S i).read x) = c.bits :=
  (F.germ i c _ (Or.inr ⟨x,hx,rfl⟩)).self_of_nhds

/-- The four genuine placed surgeries have a simultaneous raw pair action. -/
def rawSystem : RawAssembly.System (fun _ : Fin 4 ↦ Time) E where
  vertex i := (placed S i).action (F.flags i) (F.demand i)
  disjoint := by
    intro i j h
    change Disjoint (placed S i).body (placed S j).body
    simpa only [body_eq] using S.disk.rooms_disjoint i j h
  apart := by
    intro i j h s t x y hx hy
    change x ∈ (placed S i).body at hx
    change y ∈ (placed S j).body at hy
    obtain ⟨c,hc⟩ := neighbor_exists i j h
    obtain ⟨d,hd⟩ := neighbor_exists j i h.symm
    have hy' : y ∈ neighbor S i c := by simpa only [neighbor,hc,body_eq] using hy
    have hx' : x ∈ neighbor S j d := by simpa only [neighbor,hd,body_eq] using hx
    have h₁ := (placed S i).across (F.flags i) (F.saturated i c) s hx hy'
    have h₂ := (placed S j).across (F.flags j) (F.saturated j d) t hy hx'
    intro eq
    change (placed S i).point (F.flags i) s x y = (placed S j).point (F.flags j) t y x at eq
    exact disjoint_left.mp (enlarged_disjoint S hc hd) h₁ (eq.symm ▸ h₂)
  partner := by
    intro i j h t x y z hy hz
    change y ∈ (placed S j).body at hy
    change z ∈ (placed S j).body at hz
    obtain ⟨c,hc⟩ := neighbor_exists i j h
    apply (placed S i).partner (F.flags i) (F.saturated i c) t x
    · simpa only [neighbor,hc,body_eq] using hy
    · simpa only [neighbor,hc,body_eq] using hz

theorem room_eq (i : Fin 4) : F.rawSystem.room i = S.disk.room i := body_eq S i

end Selection

end
end Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalKernels
