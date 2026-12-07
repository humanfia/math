import ChallengeDeps

namespace Submission.Helpers

open LeanEval.Combinatorics.HoneycombConnectiveConstant
open Filter Set Topology

def translate (xOffset yOffset : ℤ) (vertex : HoneycombVertex) : HoneycombVertex :=
  ⟨vertex.x + xOffset, vertex.y + yOffset, vertex.side⟩

def reflect (vertex : HoneycombVertex) : HoneycombVertex :=
  ⟨-vertex.x, -vertex.y, !vertex.side⟩

@[simp]
theorem translate_x (xOffset yOffset : ℤ) (vertex : HoneycombVertex) :
    (translate xOffset yOffset vertex).x = vertex.x + xOffset :=
  rfl

@[simp]
theorem translate_y (xOffset yOffset : ℤ) (vertex : HoneycombVertex) :
    (translate xOffset yOffset vertex).y = vertex.y + yOffset :=
  rfl

@[simp]
theorem translate_side (xOffset yOffset : ℤ) (vertex : HoneycombVertex) :
    (translate xOffset yOffset vertex).side = vertex.side :=
  rfl

@[simp]
theorem reflect_x (vertex : HoneycombVertex) : (reflect vertex).x = -vertex.x :=
  rfl

@[simp]
theorem reflect_y (vertex : HoneycombVertex) : (reflect vertex).y = -vertex.y :=
  rfl

@[simp]
theorem reflect_side (vertex : HoneycombVertex) : (reflect vertex).side = !vertex.side :=
  rfl

theorem translate_step (xOffset yOffset : ℤ) (vertex : HoneycombVertex) (direction : Fin 3) :
    translate xOffset yOffset (step vertex direction) =
      step (translate xOffset yOffset vertex) direction := by
  rcases vertex with ⟨x, y, side⟩
  fin_cases direction <;> cases side <;> simp [translate, step] <;> omega

theorem reflect_step (vertex : HoneycombVertex) (direction : Fin 3) :
    reflect (step vertex direction) = step (reflect vertex) direction := by
  rcases vertex with ⟨x, y, side⟩
  fin_cases direction <;> cases side <;> simp [reflect, step] <;> omega

@[simp]
theorem translate_zero (vertex : HoneycombVertex) : translate 0 0 vertex = vertex := by
  rcases vertex with ⟨x, y, side⟩
  simp [translate]

@[simp]
theorem translate_add (x₁ y₁ x₂ y₂ : ℤ) (vertex : HoneycombVertex) :
    translate x₁ y₁ (translate x₂ y₂ vertex) = translate (x₂ + x₁) (y₂ + y₁) vertex := by
  rcases vertex with ⟨x, y, side⟩
  simp [translate, add_assoc]

@[simp]
theorem reflect_reflect (vertex : HoneycombVertex) : reflect (reflect vertex) = vertex := by
  rcases vertex with ⟨x, y, side⟩
  cases side <;> simp [reflect]

def translationEquiv (xOffset yOffset : ℤ) : HoneycombVertex ≃ HoneycombVertex where
  toFun := translate xOffset yOffset
  invFun := translate (-xOffset) (-yOffset)
  left_inv vertex := by
    rcases vertex with ⟨x, y, side⟩
    simp [translate]
  right_inv vertex := by
    rcases vertex with ⟨x, y, side⟩
    simp [translate]

def reflectionEquiv : HoneycombVertex ≃ HoneycombVertex where
  toFun := reflect
  invFun := reflect
  left_inv := reflect_reflect
  right_inv := reflect_reflect

def endpointFrom (start : HoneycombVertex) (directions : List (Fin 3)) : HoneycombVertex :=
  directions.foldl step start

theorem translate_endpointFrom (xOffset yOffset : ℤ) (start : HoneycombVertex)
    (directions : List (Fin 3)) :
    translate xOffset yOffset (endpointFrom start directions) =
      endpointFrom (translate xOffset yOffset start) directions := by
  induction directions generalizing start with
  | nil => rfl
  | cons direction directions ih =>
      change translate xOffset yOffset (endpointFrom (step start direction) directions) =
        endpointFrom (step (translate xOffset yOffset start) direction) directions
      rw [ih, translate_step]

theorem reflect_endpointFrom (start : HoneycombVertex) (directions : List (Fin 3)) :
    reflect (endpointFrom start directions) = endpointFrom (reflect start) directions := by
  induction directions generalizing start with
  | nil => rfl
  | cons direction directions ih =>
      change reflect (endpointFrom (step start direction) directions) =
        endpointFrom (step (reflect start) direction) directions
      rw [ih, reflect_step]

@[simp]
theorem endpointFrom_nil (start : HoneycombVertex) : endpointFrom start [] = start :=
  rfl

theorem endpointFrom_append (start : HoneycombVertex) (first second : List (Fin 3)) :
    endpointFrom start (first ++ second) = endpointFrom (endpointFrom start first) second := by
  simp [endpointFrom, List.foldl_append]

def recenterEquiv (base : HoneycombVertex) : HoneycombVertex ≃ HoneycombVertex :=
  if base.side then
    reflectionEquiv.trans (translationEquiv base.x base.y)
  else
    translationEquiv (-base.x) (-base.y)

@[simp]
theorem recenterEquiv_base (base : HoneycombVertex) : recenterEquiv base base = origin := by
  rcases base with ⟨x, y, side⟩
  cases side <;> simp [recenterEquiv, reflectionEquiv, translationEquiv, reflect, translate, origin]

theorem recenterEquiv_step (base vertex : HoneycombVertex) (direction : Fin 3) :
    recenterEquiv base (step vertex direction) = step (recenterEquiv base vertex) direction := by
  rcases base with ⟨x, y, side⟩
  cases side with
  | false =>
      change translate (-x) (-y) (step vertex direction) =
        step (translate (-x) (-y) vertex) direction
      exact translate_step _ _ _ _
  | true =>
      change translate x y (reflect (step vertex direction)) =
        step (translate x y (reflect vertex)) direction
      rw [reflect_step, translate_step]

theorem recenterEquiv_endpointFrom (base start : HoneycombVertex) (directions : List (Fin 3)) :
    recenterEquiv base (endpointFrom start directions) =
      endpointFrom (recenterEquiv base start) directions := by
  induction directions generalizing start with
  | nil => rfl
  | cons direction directions ih =>
      change recenterEquiv base (endpointFrom (step start direction) directions) =
        endpointFrom (step (recenterEquiv base start) direction) directions
      rw [ih, recenterEquiv_step]

theorem isSelfAvoiding_iff_injective {n : ℕ} (directions : Fin n → Fin 3) :
    IsSelfAvoiding directions ↔ Function.Injective (vertexAt directions) := by
  unfold IsSelfAvoiding visitedVertices
  simpa using
    (Finset.card_image_iff (s := (Finset.univ : Finset (Fin (n + 1))))
      (f := vertexAt directions))

def prefixDirections {m n : ℕ} (directions : Fin (m + n) → Fin 3) : Fin m → Fin 3 :=
  fun index ↦ directions (Fin.castAdd n index)

def suffixDirections {m n : ℕ} (directions : Fin (m + n) → Fin 3) : Fin n → Fin 3 :=
  fun index ↦ directions (Fin.natAdd m index)

theorem append_prefix_suffix {m n : ℕ} (directions : Fin (m + n) → Fin 3) :
    Fin.append (prefixDirections directions) (suffixDirections directions) = directions := by
  funext index
  refine Fin.addCases (fun leftIndex ↦ ?_) (fun rightIndex ↦ ?_) index
  · simp [prefixDirections]
  · simp [suffixDirections]

theorem ofFn_eq_prefix_append_suffix {m n : ℕ} (directions : Fin (m + n) → Fin 3) :
    List.ofFn directions =
      List.ofFn (prefixDirections directions) ++ List.ofFn (suffixDirections directions) := by
  calc
    List.ofFn directions =
        List.ofFn (Fin.append (prefixDirections directions) (suffixDirections directions)) := by
          rw [append_prefix_suffix]
    _ = _ := List.ofFn_fin_append _ _

def prefixVertexIndex {m n : ℕ} (index : Fin (m + 1)) : Fin (m + n + 1) :=
  ⟨index, by omega⟩

def suffixVertexIndex {m n : ℕ} (index : Fin (n + 1)) : Fin (m + n + 1) :=
  ⟨m + index, by omega⟩

theorem vertexAt_prefixDirections {m n : ℕ} (directions : Fin (m + n) → Fin 3)
    (index : Fin (m + 1)) :
    vertexAt (prefixDirections directions) index =
      vertexAt directions (prefixVertexIndex index) := by
  unfold vertexAt prefixVertexIndex
  conv_rhs => rw [ofFn_eq_prefix_append_suffix]
  conv_rhs => rw [List.take_append_of_le_length (by simp; omega)]

theorem recenter_vertexAt_suffixDirections {m n : ℕ} (directions : Fin (m + n) → Fin 3)
    (index : Fin (n + 1)) :
    recenterEquiv (endpoint (List.ofFn (prefixDirections directions)))
        (vertexAt directions (suffixVertexIndex index)) =
      vertexAt (suffixDirections directions) index := by
  have take_split :
      (List.ofFn directions).take (m + index.1) =
        List.ofFn (prefixDirections directions) ++
          (List.ofFn (suffixDirections directions)).take index.1 := by
    rw [ofFn_eq_prefix_append_suffix]
    simp [List.take_append]
  unfold vertexAt
  change
    recenterEquiv (endpointFrom origin (List.ofFn (prefixDirections directions)))
        (endpointFrom origin ((List.ofFn directions).take (m + index.1))) =
      endpointFrom origin ((List.ofFn (suffixDirections directions)).take index.1)
  rw [take_split, endpointFrom_append, recenterEquiv_endpointFrom, recenterEquiv_base]

theorem isSelfAvoiding_prefixDirections {m n : ℕ} {directions : Fin (m + n) → Fin 3}
    (selfAvoiding : IsSelfAvoiding directions) : IsSelfAvoiding (prefixDirections directions) := by
  rw [isSelfAvoiding_iff_injective] at selfAvoiding ⊢
  intro leftIndex rightIndex verticesEqual
  have fullVerticesEqual :
      vertexAt directions (prefixVertexIndex (n := n) leftIndex) =
        vertexAt directions (prefixVertexIndex (n := n) rightIndex) := by
    rw [← vertexAt_prefixDirections, ← vertexAt_prefixDirections]
    exact verticesEqual
  have fullIndicesEqual := selfAvoiding fullVerticesEqual
  apply Fin.ext
  simpa [prefixVertexIndex] using congrArg Fin.val fullIndicesEqual

theorem isSelfAvoiding_suffixDirections {m n : ℕ} {directions : Fin (m + n) → Fin 3}
    (selfAvoiding : IsSelfAvoiding directions) : IsSelfAvoiding (suffixDirections directions) := by
  rw [isSelfAvoiding_iff_injective] at selfAvoiding ⊢
  intro leftIndex rightIndex verticesEqual
  let base := endpoint (List.ofFn (prefixDirections directions))
  have recenteredVerticesEqual :
      recenterEquiv base (vertexAt directions (suffixVertexIndex (m := m) leftIndex)) =
        recenterEquiv base (vertexAt directions (suffixVertexIndex (m := m) rightIndex)) := by
    simpa [base, recenter_vertexAt_suffixDirections] using verticesEqual
  have fullVerticesEqual := (recenterEquiv base).injective recenteredVerticesEqual
  have fullIndicesEqual := selfAvoiding fullVerticesEqual
  apply Fin.ext
  have valuesEqual := congrArg Fin.val fullIndicesEqual
  simp only [suffixVertexIndex] at valuesEqual
  omega

def splitDirections {m n : ℕ} (directions : Fin (m + n) → Fin 3) :
    (Fin m → Fin 3) × (Fin n → Fin 3) :=
  (prefixDirections directions, suffixDirections directions)

theorem splitDirections_injective {m n : ℕ} :
    Function.Injective (splitDirections : (Fin (m + n) → Fin 3) →
      (Fin m → Fin 3) × (Fin n → Fin 3)) := by
  intro leftDirections rightDirections splitEqual
  have prefixEqual : prefixDirections leftDirections = prefixDirections rightDirections := by
    simpa [splitDirections] using congrArg Prod.fst splitEqual
  have suffixEqual : suffixDirections leftDirections = suffixDirections rightDirections := by
    simpa [splitDirections] using congrArg Prod.snd splitEqual
  calc
    leftDirections =
        Fin.append (prefixDirections leftDirections) (suffixDirections leftDirections) :=
      (append_prefix_suffix leftDirections).symm
    _ = Fin.append (prefixDirections rightDirections) (suffixDirections rightDirections) := by
      rw [prefixEqual, suffixEqual]
    _ = rightDirections := append_prefix_suffix rightDirections

def selfAvoidingDirections (n : ℕ) : Finset (Fin n → Fin 3) :=
  Finset.univ.filter IsSelfAvoiding

theorem walkCount_add_le_mul (m n : ℕ) :
    walkCount (m + n) ≤ walkCount m * walkCount n := by
  let fullWalks := selfAvoidingDirections (m + n)
  let prefixWalks := selfAvoidingDirections m
  let suffixWalks := selfAvoidingDirections n
  have imageSubset : fullWalks.image splitDirections ⊆ prefixWalks ×ˢ suffixWalks := by
    intro pair pairInImage
    rcases Finset.mem_image.mp pairInImage with ⟨directions, directionsInFull, rfl⟩
    have selfAvoiding := (Finset.mem_filter.mp directionsInFull).2
    simp only [Finset.mem_product, splitDirections, prefixWalks, suffixWalks,
      selfAvoidingDirections, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨isSelfAvoiding_prefixDirections selfAvoiding,
      isSelfAvoiding_suffixDirections selfAvoiding⟩
  change fullWalks.card ≤ prefixWalks.card * suffixWalks.card
  rw [← Finset.card_product]
  refine (Finset.card_image_of_injective fullWalks splitDirections_injective).symm.trans_le ?_
  exact Finset.card_le_card imageSubset

def rayDirection (index : ℕ) : Fin 3 :=
  if index % 2 = 0 then 1 else 0

def rayDirections (n : ℕ) : Fin n → Fin 3 :=
  fun index ↦ rayDirection index

def rayVertex (index : ℕ) : HoneycombVertex :=
  if index % 2 = 0 then
    ⟨-((index / 2 : ℕ) : ℤ), 0, false⟩
  else
    ⟨-((index / 2 : ℕ) : ℤ) - 1, 0, true⟩

theorem step_rayVertex (index : ℕ) :
    step (rayVertex index) (rayDirection index) = rayVertex (index + 1) := by
  by_cases even : index % 2 = 0
  · have nextOdd : (index + 1) % 2 ≠ 0 := by omega
    have nextDiv : (index + 1) / 2 = index / 2 := by omega
    simp [rayVertex, rayDirection, even, nextOdd, nextDiv, step]
  · have odd : index % 2 = 1 := by omega
    have nextEven : (index + 1) % 2 = 0 := by omega
    have nextDiv : (index + 1) / 2 = index / 2 + 1 := by omega
    simp [rayVertex, rayDirection, odd, nextEven, nextDiv, step]
    ring

theorem endpoint_rayDirections_take {n : ℕ} (index : ℕ) (index_le : index ≤ n) :
    endpoint ((List.ofFn (rayDirections n)).take index) = rayVertex index := by
  induction index with
  | zero => simp [endpoint, rayVertex, origin]
  | succ index ih =>
      rw [List.take_succ_eq_append_getElem (by simp; omega)]
      simp only [endpoint, List.foldl_append, List.foldl_cons, List.foldl_nil]
      change step (endpoint ((List.ofFn (rayDirections n)).take index))
        ((List.ofFn (rayDirections n))[index]'(by simp; omega)) = rayVertex (index + 1)
      rw [ih (by omega)]
      simpa [rayDirections] using step_rayVertex index

theorem vertexAt_rayDirections {n : ℕ} (index : Fin (n + 1)) :
    vertexAt (rayDirections n) index = rayVertex index := by
  unfold vertexAt
  exact endpoint_rayDirections_take index (by omega)

def rayProgress (vertex : HoneycombVertex) : ℤ :=
  if vertex.side then -2 * vertex.x - 1 else -2 * vertex.x

theorem rayProgress_rayVertex (index : ℕ) : rayProgress (rayVertex index) = index := by
  by_cases even : index % 2 = 0
  · have index_eq : index = 2 * (index / 2) := by omega
    simp [rayProgress, rayVertex, even]
    omega
  · have odd : index % 2 = 1 := by omega
    have index_eq : index = 2 * (index / 2) + 1 := by omega
    simp [rayProgress, rayVertex, even]
    omega

theorem rayVertex_injective : Function.Injective rayVertex := by
  intro leftIndex rightIndex verticesEqual
  have progressEqual := congrArg rayProgress verticesEqual
  rw [rayProgress_rayVertex, rayProgress_rayVertex] at progressEqual
  exact_mod_cast progressEqual

theorem rayDirections_selfAvoiding (n : ℕ) : IsSelfAvoiding (rayDirections n) := by
  rw [isSelfAvoiding_iff_injective]
  intro leftIndex rightIndex verticesEqual
  apply Fin.ext
  apply rayVertex_injective
  simpa [vertexAt_rayDirections] using verticesEqual

theorem walkCount_pos (n : ℕ) : 0 < walkCount n := by
  apply Finset.card_pos.mpr
  refine ⟨rayDirections n, ?_⟩
  simp [rayDirections_selfAvoiding]

noncomputable def logWalkCount (n : ℕ) : ℝ :=
  Real.log (walkCount n : ℝ)

theorem logWalkCount_subadditive : Subadditive logWalkCount := by
  intro m n
  have sumPositive : 0 < (walkCount (m + n) : ℝ) := by
    exact_mod_cast walkCount_pos (m + n)
  have productBound :
      (walkCount (m + n) : ℝ) ≤ (walkCount m : ℝ) * (walkCount n : ℝ) := by
    exact_mod_cast walkCount_add_le_mul m n
  calc
    logWalkCount (m + n) ≤ Real.log ((walkCount m : ℝ) * (walkCount n : ℝ)) :=
      Real.log_le_log sumPositive productBound
    _ = logWalkCount m + logWalkCount n := by
      rw [Real.log_mul]
      · rfl
      · exact_mod_cast (walkCount_pos m).ne'
      · exact_mod_cast (walkCount_pos n).ne'

theorem logWalkCount_div_bddBelow :
    BddBelow (Set.range fun n ↦ logWalkCount n / (n : ℝ)) := by
  refine ⟨0, ?_⟩
  rintro value ⟨n, rfl⟩
  apply div_nonneg
  · apply Real.log_nonneg
    exact_mod_cast walkCount_pos n
  · positivity

noncomputable def connectiveConstant : ℝ :=
  Real.exp logWalkCount_subadditive.lim

theorem connectiveConstant_pos : 0 < connectiveConstant := by
  exact Real.exp_pos _

theorem tendsto_walkCount_rpow_connectiveConstant :
    Tendsto
      (fun n ↦ (walkCount n : ℝ) ^ (1 / n : ℝ))
      atTop
      (nhds connectiveConstant) := by
  have logLimit := logWalkCount_subadditive.tendsto_lim logWalkCount_div_bddBelow
  have expLimit := logLimit.rexp
  rw [show connectiveConstant = Real.exp logWalkCount_subadditive.lim by
    rfl]
  refine expLimit.congr' ?_
  filter_upwards with n
  rw [Real.rpow_def_of_pos (by exact_mod_cast walkCount_pos n)]
  simp [logWalkCount, div_eq_mul_inv]

noncomputable def criticalFugacity : ℝ :=
  1 / Real.sqrt (2 + Real.sqrt 2)

theorem criticalFugacity_pos : 0 < criticalFugacity := by
  unfold criticalFugacity
  positivity

theorem criticalFugacity_inv :
    criticalFugacity⁻¹ = Real.sqrt (2 + Real.sqrt 2) := by
  unfold criticalFugacity
  rw [one_div, inv_inv]

theorem cos_three_pi_div_eight_pos : 0 < Real.cos (3 * Real.pi / 8) := by
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> nlinarith [Real.pi_pos]

theorem cos_pi_div_four_pos : 0 < Real.cos (Real.pi / 4) := by
  rw [Real.cos_pi_div_four]
  positivity

end Submission.Helpers
