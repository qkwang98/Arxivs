theorem cohen_compact [FiniteDimensional ℂ V] [Nontrivial V] :
    (∀ (G : Subgroup (V ≃ₗᵢ[ℂ] V)) (τ : QRType), τ.Valid → IsQRTypeOf J G τ →
      IsSymplecticReflectionGroup J G ∧
        IsSymplecticallyIrreducible J (linMaps (G : Set (V ≃ₗᵢ[ℂ] V)))) ∧
    (∀ G : Subgroup (V ≃ₗᵢ[ℂ] V), IsSymplecticReflectionGroup J G →
      IsSymplecticallyIrreducible J (linMaps (G : Set (V ≃ₗᵢ[ℂ] V))) →
      ∃! τ : QRType, τ.Valid ∧ IsQRTypeOf J G τ) ∧
    (∀ (G G' : Subgroup (V ≃ₗᵢ[ℂ] V)) (τ τ' : QRType), τ.Valid → τ'.Valid →
      IsQRTypeOf J G τ → IsQRTypeOf J G' τ' →
      ((∃ w : V ≃ₗᵢ[ℂ] V, (∀ x, J (w x) = w (J x)) ∧ G.map (MulAut.conj w).toMonoidHom = G') ↔
        τ = τ'))
