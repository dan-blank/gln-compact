import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.ThetaClass.Coordinates
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.KuhnCycle.Hecke
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.MixedLevelCochains.Fourier

noncomputable section
namespace ArtinSoluble.C.Zeta.Flip.ThetaClass
open NumberField IsDedekindDomain Filter Topology Matrix
open Z.K hiding Pl emb psi
variable {k F n : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] [Fintype n] [DecidableEq n]
  (β : Module.Basis n k F) (b : (Af k)ˣ)
  {P : Set (Pl k)} {x : n → Af k} {m d : ℕ}

theorem schwartz_add {t} (h : t ∈ coset P 0 m) (l) : schwartz P x m (l + t) = schwartz P x m l * Z.K.psi k (-(idem P * (x ⬝ᵥ t))) := by
  classical
  have : l + t ∈ coset P x m ↔ l ∈ coset P x m := and_congr (by
    rw [mk_eq, mk_eq, QuotientAddGroup.mk_add, mk_eq.1 h.1, QuotientAddGroup.mk_zero, add_zero])
    (forall₂_congr fun u hu => by rw [dotProduct_add, mul_add, AddChar.map_add_eq_mul, h.2 u hu, mul_one])
  simp only [schwartz, Set.indicator_apply, this, dotProduct_add, mul_add, neg_add, AddChar.map_add_eq_mul, ite_zero_mul, mul_assoc]

end ArtinSoluble.C.Zeta.Flip.ThetaClass
