import Mathlib

/-- Vertices of the Kneser graph on an `n`-element ground set. -/
abbrev KneserStrongTameness.Vertex (n k : ℕ) :=
  {A : Finset (Fin n) // A.card = k}

def KneserStrongTameness.graph {n k : ℕ} (hk : 0 < k) :
    SimpleGraph (KneserStrongTameness.Vertex n k) where
  Adj A B := Disjoint A.val B.val
  symm := ⟨by
    intro _ _ h
    exact disjoint_comm.mp h⟩
  loopless := ⟨fun A h => by
    have hEmpty : A.val = ∅ := disjoint_self.mp h
    have hZero : k = 0 := by simpa [hEmpty] using A.property.symm
    exact (Nat.ne_of_gt hk) hZero⟩

def KneserStrongTameness.gammaStar {V : Type*} (G : SimpleGraph V) (x y : V) : Set V :=
  {u | G.Adj x u ∧ G.dist u y = G.dist x y}

def KneserStrongTameness.gammaPlus {V : Type*} (G : SimpleGraph V) (x y : V) : Set V :=
  {u | G.Adj x u ∧ G.dist u y = G.dist x y + 1}

/-- Keep the vertices of the first set with a witness in the second set. -/
def KneserStrongTameness.withWitness {V : Type*} (G : SimpleGraph V)
    (left right : Set V) (d : ℕ) : Set V :=
  {u | u ∈ left ∧ ∃ w ∈ right, G.dist u w = d}

def KneserStrongTameness.gammaMinus {V : Type*} (G : SimpleGraph V) (x y : V) : Set V :=
  KneserStrongTameness.withWitness G (KneserStrongTameness.gammaStar G x y)
    (KneserStrongTameness.gammaStar G y x) (G.dist x y - 1)

def KneserStrongTameness.gammaZero {V : Type*} (G : SimpleGraph V) (x y : V) : Set V :=
  KneserStrongTameness.withWitness G (KneserStrongTameness.gammaPlus G x y)
    (KneserStrongTameness.gammaPlus G y x) (G.dist x y)

def KneserStrongTameness.gammaOne {V : Type*} (G : SimpleGraph V) (x y : V) : Set V :=
  KneserStrongTameness.withWitness G
    (KneserStrongTameness.gammaPlus G x y \ KneserStrongTameness.gammaZero G x y)
    (KneserStrongTameness.gammaPlus G y x \ KneserStrongTameness.gammaZero G y x)
    (G.dist x y + 1)

def KneserStrongTameness.LayerMatching {V : Type*} (G : SimpleGraph V)
    (left right : Set V) (d : ℕ) : Prop :=
  ∃ e : (↥left) ≃ (↥right), ∀ u : left, G.dist u.val (e u).val = d

/-- Definition 5.1 in the equivalent perfect-matching form of Lemma 5.2. -/
def KneserStrongTameness.TameAt {V : Type*} (G : SimpleGraph V) (x y : V) : Prop :=
  Nat.card (G.neighborSet x) = Nat.card (G.neighborSet y) ∧
  KneserStrongTameness.LayerMatching G (KneserStrongTameness.gammaMinus G x y)
    (KneserStrongTameness.gammaMinus G y x) (G.dist x y - 1) ∧
  KneserStrongTameness.LayerMatching G (KneserStrongTameness.gammaZero G x y)
    (KneserStrongTameness.gammaZero G y x) (G.dist x y) ∧
  KneserStrongTameness.LayerMatching G (KneserStrongTameness.gammaOne G x y)
    (KneserStrongTameness.gammaOne G y x) (G.dist x y + 1)

/-- A cover of the layer graph on a disjoint union of the two sides. -/
def KneserStrongTameness.LayerCover {V : Type*} (G : SimpleGraph V)
    {left right : Set V} (d : ℕ) (C : Set ((↥left) ⊕ (↥right))) : Prop :=
  ∀ (u : left) (w : right), G.dist u.val w.val = d → Sum.inl u ∈ C ∨ Sum.inr w ∈ C

def KneserStrongTameness.MinimumLayerCover {V : Type*} [Finite V] (G : SimpleGraph V)
    {left right : Set V} (d : ℕ) (C : Set ((↥left) ⊕ (↥right))) : Prop :=
  KneserStrongTameness.LayerCover G d C ∧
    ∀ D : Set ((↥left) ⊕ (↥right)), KneserStrongTameness.LayerCover G d D →
      Nat.card C ≤ Nat.card D

/-- A mixed pair as in Lemma 3.3(iv), with neither endpoint in its zero layer. -/
def KneserStrongTameness.EligibleMixedPair {V : Type*} (G : SimpleGraph V)
    (x y u w : V) : Prop :=
  ((u ∈ KneserStrongTameness.gammaStar G x y ∧ w ∈ KneserStrongTameness.gammaPlus G y x) ∨
   (u ∈ KneserStrongTameness.gammaPlus G x y ∧ w ∈ KneserStrongTameness.gammaStar G y x)) ∧
  G.dist u w = G.dist x y ∧
  u ∉ KneserStrongTameness.gammaZero G x y ∧ w ∉ KneserStrongTameness.gammaZero G y x

def KneserStrongTameness.Meets {V : Type*} {left right : Set V}
    (C : Set ((↥left) ⊕ (↥right))) (u w : V) : Prop :=
  (∃ hu : u ∈ left, Sum.inl ⟨u, hu⟩ ∈ C) ∨
  (∃ hw : w ∈ right, Sum.inr ⟨w, hw⟩ ∈ C)

def KneserStrongTameness.CoveringCondition {V : Type*} [Finite V] (G : SimpleGraph V)
    (x y : V) : Prop :=
  ∃ Cminus : Set ((↥(KneserStrongTameness.gammaMinus G x y)) ⊕
      (↥(KneserStrongTameness.gammaMinus G y x))),
    ∃ Cone : Set ((↥(KneserStrongTameness.gammaOne G x y)) ⊕
        (↥(KneserStrongTameness.gammaOne G y x))),
      KneserStrongTameness.MinimumLayerCover G (G.dist x y - 1) Cminus ∧
      KneserStrongTameness.MinimumLayerCover G (G.dist x y + 1) Cone ∧
      ∀ u w : V, KneserStrongTameness.EligibleMixedPair G x y u w →
        KneserStrongTameness.Meets Cminus u w ∨ KneserStrongTameness.Meets Cone u w

/-- Strong tameness at a distinct pair, in the sense of Definition 5.3. -/
def KneserStrongTameness.StronglyTameAt {V : Type*} [Finite V] (G : SimpleGraph V)
    (x y : V) : Prop :=
  KneserStrongTameness.TameAt G x y ∧ KneserStrongTameness.CoveringCondition G x y

/-- Mijailovic–Petrache, arXiv:2612.06772v1, Question 9.1, strong-tameness clause. -/
def wishpool_target_prop : Prop :=
  ∀ n k : ℕ, ∀ (hmin : 2 * k + 1 ≤ n) (hmax : n ≤ 3 * k - 2),
    (∀ A B : KneserStrongTameness.Vertex n k, A ≠ B →
      KneserStrongTameness.StronglyTameAt (KneserStrongTameness.graph (by omega : 0 < k)) A B) ↔
    n - 2 * k = 1 ∨ (n - 2 * k = 2 ∧ k % 4 ≠ 3)
