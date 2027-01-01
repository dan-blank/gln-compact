import ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.Defs
import ArtinConjecture.SolubleLayers.SelmerGroups.Lines.AuxiliaryPrimesDefs
import ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.EulerFactors
import ArtinConjecture.SolubleLayers.SelmerGroups.AuxiliaryPrimes
import ArtinConjecture.SolubleLayers.Algebra.Measures.ExpansionLemmas
import ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
noncomputable section
namespace ArtinSoluble.System
open Iwasawa Expansion
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {A B ι : Type} [CommRing A] [CommRing B]
  {S T U : Set (Place p)} {θ : System K.toSubgroup A} {Q : ι → Marked p}
  {f : Iwasawa A (Cl K.toSubgroup S) →+* B} {𝒞 𝒞' : Marked p → Prop}

theorem zpFinite (h : IsLevel K S) : IsFiniteZpModule p (Cl K.toSubgroup S) where
  prime := Fact.out
  isTopologicalGroup := inferInstance
  compactSpace := inferInstance
  totallyDisconnectedSpace := inferInstance
  pow_mem U g := (Cl.exists_pow_mem U).imp fun _ h => h g
  fg := (Cl.fg h.toIsPrimeSet).imp fun s hs => by
    rw [dense_iff_closure_eq, ← Subgroup.topologicalClosure_coe, hs]; rfl

theorem cl_tau {q : Marked p} (h : q.IsDeep K) (hS : q.w ∉ S) : cl K S q.τ = 1 :=
  cl_eq_one_of_mem_I hS h.isTau.1.1

variable [PComplete p A]

theorem lower_surjective (hT : IsLevel K T) (hU : IsLevel K U) (h : U ⊆ T) : Function.Surjective (lower K A h) := by
  have := zpFinite hT
  have := zpFinite hU
  exact push_surjective (Cl.map_surjective _ h)

end ArtinSoluble.System
