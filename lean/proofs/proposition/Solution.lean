-- trureturing-ref: 2ba7a2390c14cf5bbb1edb249fd808df0838f758
import Target
import D5.S3.Combinatorics.Graph.Kneser.Transport

open D5.S3.Combinatorics.Graph.Kneser

private theorem kneser_graph_eq {n k : ℕ} (hk : 0 < k) :
    KneserStrongTameness.graph (n := n) hk = graph (n := n) hk :=
  rfl

/-- Compare the three perfect matchings in the target with the matching form of
tameness used by the fixed transport module. -/
private theorem matching_tame_iff {V : Type*} [Finite V]
    (G : SimpleGraph V) (x y : V) :
    KneserStrongTameness.TameAt G x y ↔ MatchingLayers.TameAt G x y := by
  have minus :
      MatchingLayers.LayerPerfectMatching G x y .neg ↔
        KneserStrongTameness.LayerMatching G (KneserStrongTameness.gammaMinus G x y)
          (KneserStrongTameness.gammaMinus G y x) (G.dist x y - 1) :=
    MatchingLayers.layerPerfectMatching_iff_equiv G x y .neg
  have zero :
      MatchingLayers.LayerPerfectMatching G x y .zero ↔
        KneserStrongTameness.LayerMatching G (KneserStrongTameness.gammaZero G x y)
          (KneserStrongTameness.gammaZero G y x) (G.dist x y) :=
    MatchingLayers.layerPerfectMatching_iff_equiv G x y .zero
  have one :
      MatchingLayers.LayerPerfectMatching G x y .one ↔
        KneserStrongTameness.LayerMatching G (KneserStrongTameness.gammaOne G x y)
          (KneserStrongTameness.gammaOne G y x) (G.dist x y + 1) :=
    MatchingLayers.layerPerfectMatching_iff_equiv G x y .one
  constructor
  · rintro ⟨degrees, hm, hz, ho⟩
    refine ⟨degrees, ?_⟩
    intro i
    cases i
    · exact minus.mpr hm
    · exact zero.mpr hz
    · exact one.mpr ho
  · rintro ⟨degrees, layers⟩
    exact ⟨degrees, minus.mp (layers .neg), zero.mp (layers .zero), one.mp (layers .one)⟩

/-- Each edge is an opposite-side pair at the layer's prescribed distance. -/
private theorem layer_cover_iff {V : Type*} (G : SimpleGraph V) (x y : V)
    (i : MatchingLayers.Layer)
    (C : Set (MatchingLayers.layerSet G x y i ⊕ MatchingLayers.layerSet G y x i)) :
    KneserStrongTameness.LayerCover G (MatchingLayers.target G x y i) C ↔
      (MatchingLayers.layerGraph G x y i).IsVertexCover C := by
  constructor
  · intro cover a b hab
    cases a with
    | inl u =>
      cases b with
      | inl v => exact False.elim hab
      | inr w => exact cover u w hab
    | inr w =>
      cases b with
      | inl u => exact (cover u w hab).symm
      | inr v => exact False.elim hab
  · intro cover u w huw
    exact @cover (.inl u) (.inr w) huw

/-- On finite layers, minimizing natural cardinality is equivalent to
attaining the graph's vertex cover number. -/
private theorem minimum_layer_cover_iff {V : Type*} [Finite V]
    (G : SimpleGraph V) (x y : V) (i : MatchingLayers.Layer)
    (C : Set (MatchingLayers.layerSet G x y i ⊕ MatchingLayers.layerSet G y x i)) :
    KneserStrongTameness.MinimumLayerCover G (MatchingLayers.target G x y i) C ↔
      (MatchingLayers.layerGraph G x y i).IsVertexCover C ∧
      C.encard = (MatchingLayers.layerGraph G x y i).vertexCoverNum := by
  have card_le (D : Set (MatchingLayers.layerSet G x y i ⊕ MatchingLayers.layerSet G y x i)) :
      Nat.card C ≤ Nat.card D ↔ C.encard ≤ D.encard := by
    simp only [Set.encard, ENat.card_eq_coe_natCard, ENat.natCast_le_natCast]
  constructor
  · rintro ⟨cover, minimal⟩
    have hC := (layer_cover_iff G x y i C).mp cover
    obtain ⟨D, hcard, hD⟩ := (MatchingLayers.layerGraph G x y i).vertexCoverNum_exists
    refine ⟨hC, le_antisymm ?_ hC.vertexCoverNum_le⟩
    rw [← hcard]
    exact (card_le D).mp (minimal D ((layer_cover_iff G x y i D).mpr hD))
  · rintro ⟨cover, hcard⟩
    refine ⟨(layer_cover_iff G x y i C).mpr cover, ?_⟩
    intro D hD
    apply (card_le D).mpr
    rw [hcard]
    exact ((layer_cover_iff G x y i D).mp hD).vertexCoverNum_le

private theorem eligible_mixed_pair_iff {V : Type*}
    (G : SimpleGraph V) (x y u w : V) :
    KneserStrongTameness.EligibleMixedPair G x y u w ↔
      MatchingLayers.EligibleMixedPair G x y u w := by
  unfold KneserStrongTameness.EligibleMixedPair MatchingLayers.EligibleMixedPair
    MatchingLayers.MixedPair
  constructor
  · rintro ⟨parts, distance, left, right⟩
    exact ⟨⟨parts, distance⟩, left, right⟩
  · rintro ⟨⟨parts, distance⟩, left, right⟩
    exact ⟨parts, distance, left, right⟩

private theorem covering_condition_iff {V : Type*} [Finite V]
    (G : SimpleGraph V) (x y : V) :
    KneserStrongTameness.CoveringCondition G x y ↔ MatchingLayers.CoveringCondition G x y := by
  constructor
  · rintro ⟨Cneg, Cone, neg, one, mixed⟩
    have hneg := (minimum_layer_cover_iff G x y .neg Cneg).mp neg
    have hone := (minimum_layer_cover_iff G x y .one Cone).mp one
    refine ⟨Cneg, Cone, hneg.1, hneg.2, hone.1, hone.2, ?_⟩
    intro u w eligible
    exact mixed u w ((eligible_mixed_pair_iff G x y u w).mpr eligible)
  · rintro ⟨Cneg, Cone, negCover, negCard, oneCover, oneCard, mixed⟩
    refine ⟨Cneg, Cone, (minimum_layer_cover_iff G x y .neg Cneg).mpr ⟨negCover, negCard⟩,
      (minimum_layer_cover_iff G x y .one Cone).mpr ⟨oneCover, oneCard⟩, ?_⟩
    intro u w eligible
    exact mixed u w ((eligible_mixed_pair_iff G x y u w).mp eligible)

/-- The fixed classification at all distinct Kneser pairs, in the target's
independent matching and cover definitions. -/
theorem wishpool_solution : wishpool_target_prop := by
  intro n k hmin hmax
  have hk : 0 < k := by omega
  have hn : 2 * k < n := by omega
  rw [kneser_graph_eq (n := n) hk]
  refine Iff.trans ?_ (Transport.kneser_sourceStronglyTame_iff hmin hmax)
  refine forall_congr' fun A => forall_congr' fun B => forall_congr' fun hne => ?_
  refine Iff.trans ?_ (Transport.sourceStronglyTameAt_iff_stronglyTameAt (graph hk) A B hne
    (reachable hk hn A B)).symm
  exact and_congr (matching_tame_iff (graph hk) A B) (covering_condition_iff (graph hk) A B)
