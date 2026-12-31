import ArtinConjecture.SolubleLayers.BoundaryPoints.SelmerConditions.Point
import ArtinConjecture.SolubleLayers.SelmerGroups.Selmer.Lifting
import ArtinConjecture.SolubleLayers.SelmerGroups.Lines.GaloisNumbers
import ArtinConjecture.SolubleLayers.BoundaryPoints.CocycleAlgebra.Values

open Matrix Function Module LinearMap Filter IsLocalRing

namespace ArtinSoluble.D.Cond
open Tate Selmer Lines

variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {S Z : Set (Place p)} {A R k ν σ : Type} [CommRing A] [CommRing R] [Field k]
  [Algebra A R] [Algebra A k] [Algebra R k] [Fintype ν] [DecidableEq ν] [Fintype σ] {v : σ → Place p}

structure IsGalUnit (A : Type) [CommRing A] [Algebra A R] [Algebra A k] (ρ : MatRep K.toSubgroup ν R) (S Z : Set (Place p))
    (L : Submodule R (∀ i, Loc K.toSubgroup (v i) → ν → R)) (L₀ : Submodule k (∀ i, Loc K.toSubgroup (v i) → ν → k))
    (Ln : Set (Marked p)) (ℓ e : Marked p → ν → R) (D : Finset (Marked p) → R) : Prop where
  surj : Surjective (algebraMap R k)
  nonempty : Z.Nonempty
  cond : IsCond A ρ S Z L
  reg : IsRegular A (ρ.base k) S Z L₀
  inv : ∀ i, ∀ y ∈ localInv (ρ.base k).lin (v i), ∃ x ∈ localInv ρ.lin (v i), algebraMap R k ∘ x = y
  gen : ∃ (m : ℕ) (x : Fin m → _), Bd ρ v ⊔ Submodule.span R (Set.range x) = L ∧
    Bd (ρ.base k) v ⊔ Submodule.span k (Set.range fun t i => red k (x t i)) = L₀ ∧ m + finrank k (Bd (ρ.base k) v) ≤ finrank k L₀
  line : ∀ q ∈ Ln, IsLine ρ S q (ℓ q) (e q)
  unit : ∀ J : Finset _, ↑J ⊆ Ln → Distinct K J →
    (IsUnit (D J) ↔ SelmerCocycles₂ A (ρ.base k) S L₀ (red k ℓ) J ≤ range (cobd (ρ.base k).lin))

theorem exists_compl {V : Type} [AddCommGroup V] [Module k V] (B C : Submodule k V) [FiniteDimensional k C] :
    ∃ U ≤ C, Disjoint U B ∧ B ⊓ C ⊔ U = C ∧ finrank k C = finrank k ↥(B ⊓ C) + finrank k U := by
  obtain ⟨U, h1, h2⟩ := IsModularLattice.exists_disjoint_and_sup_eq (inf_le_right : B ⊓ C ≤ C)
  have le : U ≤ C := le_sup_right.trans h2.le
  have := Submodule.finiteDimensional_of_le le
  refine ⟨U, le, disjoint_iff_inf_le.2 fun x hx => h1.le_bot ⟨⟨hx.2, le hx.1⟩, hx.1⟩, h2, ?_⟩
  rw [← Submodule.finrank_sup_add_finrank_inf_eq, h2, h1.eq_bot, finrank_bot, add_zero]

variable [CA.IsCNL A] {ρ : MatRep K.toSubgroup ν R} {L : Submodule R (∀ i, Loc K.toSubgroup (v i) → ν → R)}
  {L₀ : Submodule k (∀ i, Loc K.toSubgroup (v i) → ν → k)} {Ln Ln' : Set (Marked p)} {ℓ e : Marked p → ν → R}
  {D : Finset (Marked p) → R} {J W : Finset (Marked p)} {l₀ e₀ : ν → R} [IsLocalRing R]

variable [IsScalarTower A R k]

namespace IsGalUnit
variable (g : IsGalUnit A ρ S Z L L₀ Ln ℓ e D)
include g

theorem lines₀ (h : ↑J ⊆ Ln) (d : Distinct K J) : AreLines (ρ.base k) S (red k ℓ) (red k e) J :=
  ⟨fun q hq => (g.line q (h hq)).base k, d⟩

theorem exists_dual (hJ : ↑J ⊆ Ln) (d : Distinct K J) (hu : IsUnit (D J)) (y : J → R) :
    ∃ b ∈ (ρ.tate A).selmerCocyclesTrivialOn A (lev K S J) (S \ Z), (∀ x ∈ L, pr A x b = 0) ∧ co K e J J b = y := by
  have := IsLocalHom.of_surjective _ g.surj
  have c := g.cond
  have h0 := (g.unit J hJ d).1 hu
  have l := g.lines₀ hJ d
  obtain ⟨m, x, hx, hx₀, hm⟩ := g.gen
  obtain ⟨G, hG⟩ := c.exists_forms e J (lev K S J) (S \ Z) hx
  obtain ⟨o, -⟩ := c.reps.surj _ g.nonempty.some_mem
  have lift := exists_lift_tate (S := lev K S J) (Z := lev K Z J) g.surj c.complex (Bundle.level c.level _)
    (fun g hg w => Or.imp (c.stable g hg w) ((isPrimeSet_primes _ _).stable g hg w)) (Set.union_subset_union_left _ c.subset)
    (c.rep.mono Set.subset_union_left) (l.reps c.stable c.subset c.reps) (.inl o) (fun h hh => h0
      ⟨⟨hh.1, g.reg.bd fun i _ => (mem_trivialOn_iff hh.1 c.reps).1 (fun w hw => hh.2 w (.inl hw)) i⟩,
        co_self_eq_zero.2 fun q hq => by
          obtain ⟨a, ha⟩ := hh.2 q.w (.inr (Bundle.mem_primes _ (Subtype.val : J → _) ⟨q, hq⟩))
          rw [ha _ (Bundle.φ_smul (l.line q hq).std.1), MatRep.lin_apply, dotProduct_sub, dotProduct_mulVec, (l.line q hq).row,
            sub_self]⟩) (by
      rintro (i | q) y hy
      · exact g.inv i y hy
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (((l.line q q.2).localInv_eq g.reg.rep).le hy)
      obtain ⟨a, rfl⟩ := g.surj a
      exact ⟨_, ((g.line q (hJ q.2)).localInv_eq c.rep).ge (Submodule.mem_span_singleton.2 ⟨a, rfl⟩),
        funext fun _ => map_mul (algebraMap R k) _ _⟩)
  rw [l.diff c.level.stable] at lift
  have : ∀ y, ∃ b, algebraMap R k ∘ G b = y := fun y => by
    obtain ⟨b₀, hb₀, rfl⟩ := g.reg.dual_surj l h0 hx₀ hm y
    obtain ⟨b, hb, rfl⟩ := lift b₀ hb₀
    refine ⟨⟨b, hb⟩, ?_⟩
    rw [hG]; ext (t | q)
    · exact (map_sum (algebraMap R k) _ _).trans (Finset.sum_congr rfl fun i _ => ((c.rep.isTate (v i)).pair_algHom
        (c.cocycle _ (hx.le (Submodule.mem_sup_right (Submodule.subset_span ⟨t, rfl⟩))) i) (loc_mem hb.1 _)
        (IsScalarTower.toAlgHom A R k)).symm)
    · exact (algebraMap R k).map_dotProduct _ _
  choose b hb using fun t => this ((1 : Matrix (Fin m ⊕ J) _ k) t)
  obtain ⟨a, ha⟩ := (vecMul_surjective_iff_isUnit (A := of fun t => G (b t))).2 (by
    rw [Matrix.isUnit_iff_isUnit_det, ← isUnit_map_iff (algebraMap R k), RingHom.map_det,
      show (algebraMap R k).mapMatrix (of fun t => G (b t)) = 1 from funext hb]; simp) (Sum.elim 0 y)
  obtain ⟨b, H⟩ : ∃ b, G b = Sum.elim (0 : Fin m → R) y :=
    ⟨∑ t, a t • b t, by simp only [← ha, vecMul_eq_sum, map_sum, _root_.map_smul]; rfl⟩
  rw [hG] at H
  exact ⟨b, b.2, c.pr_eq_zero_of_generators hx b.2 fun t => congrFun H (.inl t), funext fun q => congrFun H (.inr q)⟩

end IsGalUnit

theorem IsGalUnit.of_field {ρ : MatRep K.toSubgroup ν k} {ℓ e : Marked p → ν → k} {D : Finset (Marked p) → k}
    (c : IsRegular A ρ S Z L₀) (hZ : Z.Nonempty) (line : ∀ q ∈ Ln, IsLine ρ S q (ℓ q) (e q))
    (zero : ∀ J : Finset _, ↑J ⊆ Ln → Distinct K J → (D J ≠ 0 ↔ SelmerCocycles₂ A ρ S L₀ ℓ J ≤ range (cobd ρ.lin))) :
    IsGalUnit A ρ S Z L₀ L₀ Ln ℓ e D where
  surj := surjective_id
  nonempty := hZ
  cond := c.1
  reg := c
  inv _ y hy := ⟨y, hy, rfl⟩
  gen := by
    have := (c.fd ∅).2.2.2.1
    obtain ⟨U, hU, -, s, r⟩ := exists_compl (Bd ρ v) L₀
    have := Submodule.finiteDimensional_of_le hU
    rw [inf_eq_left.2 c.bd] at s r
    have : Bd ρ v ⊔ Submodule.span k (Set.range (U.subtype ∘ finBasis k U)) = L₀ := by
      rwa [Set.range_comp, Submodule.span_image, Basis.span_eq, Submodule.map_subtype_top]
    exact ⟨_, _, this, this, (r.trans (add_comm _ _)).ge⟩
  line := line
  unit J h d := isUnit_iff_ne_zero.trans (zero J h d)

end ArtinSoluble.D.Cond
