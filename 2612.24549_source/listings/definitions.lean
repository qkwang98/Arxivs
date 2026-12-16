structure QuaternionicStructure (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] where
  toLinearMap : V →ₗ⋆[ℂ] V
  inner_map_map' : ∀ x y, ⟪toLinearMap x, toLinearMap y⟫_ℂ = ⟪y, x⟫_ℂ
  map_map' : ∀ x, toLinearMap (toLinearMap x) = -x

def IsSymplecticReflection (g : End ℂ V) : Prop :=
  IsOfFinOrder g ∧ finrank ℂ (LinearMap.range (1 - g)) = 2

def IsSymplecticReflectionGroup (J : QuaternionicStructure V) (G : Subgroup (V ≃ₗᵢ[ℂ] V)) :
    Prop :=
  Finite G ∧ (∀ g ∈ G, ∀ x, J (g x) = g (J x)) ∧
    Subgroup.closure {g | g ∈ G ∧ IsSymplecticReflection (linMap g)} = G

def IsSymplecticallyIrreducible (S : Set (End ℂ V)) : Prop :=
  ∀ E : Submodule ℂ V, J.IsStable E → (∀ g ∈ S, E.map g ≤ E) → E = ⊥ ∨ E = ⊤
