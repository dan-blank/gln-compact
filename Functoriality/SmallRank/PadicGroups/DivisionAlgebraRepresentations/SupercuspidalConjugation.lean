import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.IntermediateStatements
import Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.CharacterDecomposition
import Functoriality.SmallRank.HeckeAlgebras.Congruences.CommonPrime
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Functoriality.SmallRank.PadicGroups.DivisionAlgebraRepresentations.CharactersMatchingElements
import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.UnitaryGroupDefs
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions Polynomial
open AutomorphicComparison (Rp)
open WeilDeligneTheory (Mat Pt)

set_option linter.unusedSectionVars false
namespace DefiniteUnitaryGroup
open WeilDeligneTheory
variable {W : Type} [Group W] {n : ℕ}

theorem char_mem {ι : Type} [Fintype ι] (α β : ι → W →* ℂˣ) (h : ∀ g, ∑ i, (α i g : ℂ) = ∑ i, (β i g : ℂ))
    (i : ι) : ∃ j, α i = β j := by
  have := multiset_map_sum_injective (linearIndependent_monoidHom W ℂ)
    (a₁ := Finset.univ.val.map fun i => (Units.coeHom ℂ).comp (α i))
    (a₂ := Finset.univ.val.map fun i => (Units.coeHom ℂ).comp (β i)) (by
      funext g; simpa [Finset.sum_apply] using h g)
  obtain ⟨j, -, hj⟩ := Multiset.mem_map.1 (this ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ_val i))
  exact ⟨j, MonoidHom.ext fun g => Units.ext (DFunLike.congr_fun hj g).symm⟩

theorem ex_aut {M e : ℕ} (hM : 0 < M) (he : e.Coprime M) :
    ∃ s : ℂ ≃+* ℂ, ∀ z : ℂ, z ^ M = 1 → s z = z ^ e := by
  have : NeZero M := ⟨hM.ne'⟩
  have hζ := Complex.isPrimitiveRoot_exp M hM.ne'
  have : IsDomain (AdjoinRoot (cyclotomic M ℤ)) :=
    AdjoinRoot.isDomain_of_prime (cyclotomic.irreducible hM).prime
  have := (cyclotomic.monic M ℤ).finite_adjoinRoot
  have r : ∀ {z : ℂ}, IsPrimitiveRoot z M → eval₂ (Int.castRingHom ℂ) z (cyclotomic M ℤ) = 0 := fun h => by
    rw [← eval_map, map_cyclotomic]; exact h.isRoot_cyclotomic hM
  obtain ⟨s, hs⟩ := CellEstimates.HeckeCongruences.exists_aut (AdjoinRoot.lift _ _ (r hζ)) (AdjoinRoot.lift _ _ (r (hζ.pow_of_coprime e he)))
  refine ⟨s, fun z hz => ?_⟩
  obtain ⟨k, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
  have := hs (AdjoinRoot.root _)
  rw [AdjoinRoot.lift_root, AdjoinRoot.lift_root] at this
  rw [map_pow, this, pow_right_comm]

end DefiniteUnitaryGroup
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions Polynomial
open AutomorphicComparison (Rp)
open WeilDeligneTheory (Mat Pt)

set_option linter.unusedSectionVars false
namespace DefiniteUnitaryGroup
open WeilDeligneTheory AutomorphicRepresentationsGL
theorem sum_reidx {M : Type} [AddCommMonoid M] {n c : ℕ} (hn : 0 < n) (hc : c.Coprime n) (a : ℕ) (f : ℕ → M)
    (hf : ∀ i, f (i % n) = f i) : ∑ j : Fin n, f (c * j + a) = ∑ j : Fin n, f j := by
  let e : Fin n → Fin n := fun j => ⟨(c * j + a) % n, Nat.mod_lt _ hn⟩
  have : Function.Injective e := fun i j h => Fin.ext (Nat.ModEq.eq_of_lt_of_lt
    (Nat.ModEq.cancel_left_of_coprime hc.symm (Nat.ModEq.add_right_cancel' a (congrArg Fin.val h))) i.2 j.2)
  exact Fintype.sum_bijective e (Finite.injective_iff_bijective.1 this) _ _ fun j => (hf _).symm
theorem root_pow {t a b : ℕ} {ζ : ℂ} (h : ζ ^ t = 1) (e : (a : ZMod t) = b) : ζ ^ a = ζ ^ b := by
  rw [pow_eq_pow_mod a h, pow_eq_pow_mod b h, (ZMod.natCast_eq_natCast_iff' _ _ _).1 e]
section
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {w : Pl E} (N : ReducedNormProperties n E B) {L : LocDiv n B w} {ϖ : (Ew E w)ˣ}
noncomputable abbrev sc (B : Type) [DivisionRing B] [Algebra E B] {w : Pl E} : (Ew E w)ˣ →* (LocalAlgebraAt B w)ˣ :=
  Units.map (algebraMap (Ew E w) (LocalAlgebraAt B w)).toMonoidHom
def IsNonScalar (x : LocalAlgebraAt B w) : Prop := ∀ a, x ≠ algebraMap (Ew E w) _ a
include N
theorem IsNonScalar.irr (hn : n.Prime) (hd : Module.finrank E B = n ^ 2) (hD : ∀ x : LocalAlgebraAt B w, x ≠ 0 → IsUnit x)
    {x : LocalAlgebraAt B w} (h : IsNonScalar x) {p} (hp : IsPrd n (Ew E w) x p) : Irreducible p := by
  have : Nontrivial (LocalAlgebraAt B w) := ⟨x, 0, fun c => h 0 (by simp [c])⟩
  have : NoZeroDivisors (LocalAlgebraAt B w) := ⟨fun {a b} e => or_iff_not_imp_left.2 fun c => (hD a c).mul_right_eq_zero.1 e⟩
  have : IsDomain (LocalAlgebraAt B w) := NoZeroDivisors.to_isDomain _
  have i := Algebra.IsIntegral.isIntegral (R := Ew E w) x
  have ir := minpoly.irreducible i
  obtain ⟨k, r, h1, h2⟩ := WfDvdMonoid.max_power_factor hp.1.ne_zero ir
  have u : IsUnit r := by
    by_contra c
    obtain ⟨π, a, b⟩ := WfDvdMonoid.exists_irreducible_factor c (right_ne_zero_of_mul (h2 ▸ hp.1.ne_zero))
    let e := Module.finBasis (Ew E w) (LocalAlgebraAt B w)
    have := dvd_of_separable_dvd_charpoly_of_aeval_eq_zero (Algebra.leftMulMatrix e x) a.separable (r := minpoly _ x) (by
      rw [Algebra.leftMulMatrix_apply, LinearMap.charpoly_toMatrix]
      exact (((b.mul_left _).trans (dvd_of_eq h2.symm)).trans (dvd_pow_self p hn.ne_zero)).trans (dvd_of_eq hp.2))
      (by rw [aeval_algHom_apply, minpoly.aeval, map_zero])
    exact h1 ((a.dvd_symm ir this).trans b)
  have d := natDegree_eq_of_isPrd_local N hn.pos hd hp
  rw [h2, natDegree_mul (pow_ne_zero _ ir.ne_zero) u.ne_zero, natDegree_pow, natDegree_eq_zero_of_isUnit u,
    add_zero] at d
  rcases (Nat.dvd_prime hn).1 (Dvd.intro_left _ d) with e | e
  · obtain ⟨a, ha⟩ := minpoly.natDegree_eq_one_iff.1 e
    exact (h a ha.symm).elim
  · rw [e] at d
    rw [h2, Nat.eq_of_mul_eq_mul_right hn.pos (d.trans (one_mul n).symm), pow_one]
    exact (irreducible_mul_isUnit u).2 ir
variable (hn : n.Prime) (hd : Module.finrank E B = n ^ 2) (hD : ∀ x : LocalAlgebraAt B w, x ≠ 0 → IsUnit x)
include hn hd hD
theorem IsNonScalar.match {g' : (LocalAlgebraAt B w)ˣ} (h : IsNonScalar (g' : LocalAlgebraAt B w)) {g : AutomorphicComparison.GLv (Fin n) w}
    (h' : ∀ p, IsPrd n (Ew E w) (g' : LocalAlgebraAt B w) p → aeval g.val p = 0) : Match g g' := by
  obtain ⟨p, hp⟩ := N.ex _ (g' : LocalAlgebraAt B w)
  have ir := h.irr N hn hd hD hp
  have : Nonempty (Fin n) := ⟨⟨0, hn.pos⟩⟩
  have e := minpoly.eq_of_irreducible_of_monic ir (h' p hp) hp.1
  have : g.val.charpoly = p := eq_of_monic_of_dvd_of_natDegree_le hp.1 g.val.charpoly_monic
    (e ▸ g.val.minpoly_dvd_charpoly) (by simp [natDegree_eq_of_isPrd_local N hn.pos hd hp])
  exact ⟨this ▸ ir.separable, this ▸ hp⟩
theorem IsNonScalar.ex {g' : (LocalAlgebraAt B w)ˣ} (h : IsNonScalar (g' : LocalAlgebraAt B w)) : ∃ g : AutomorphicComparison.GLv (Fin n) w, Match g g' := by
  obtain ⟨p, hp⟩ := N.ex _ (g' : LocalAlgebraAt B w)
  have := Fact.mk (h.irr N hn hd hD hp)
  let b := (AdjoinRoot.powerBasis hp.1.ne_zero).basis.reindex (finCongr (natDegree_eq_of_isPrd_local N hn.pos hd hp))
  have r : AdjoinRoot.root p ≠ 0 := fun c => by
    have := AdjoinRoot.aeval_eq (f := p) X
    rw [aeval_X, c, eq_comm, AdjoinRoot.mk_eq_zero] at this
    have := (natDegree_le_of_dvd this X_ne_zero).trans natDegree_X_le
    rw [natDegree_eq_of_isPrd_local N hn.pos hd hp] at this
    exact hn.one_lt.not_ge this
  refine ⟨Units.map (Algebra.leftMulMatrix b).toMonoidHom (Units.mk0 _ r), h.match N hn hd hD fun q hq => ?_⟩
  rw [N.uniq _ _ _ _ hq hp]
  exact (aeval_algHom_apply (Algebra.leftMulMatrix b) _ p).trans (by simp)
theorem IsNonScalar.smul {g' : (LocalAlgebraAt B w)ˣ} (h : IsNonScalar (g' : LocalAlgebraAt B w)) {g : AutomorphicComparison.GLv (Fin n) w} (m : Match g g')
    (u : (Ew E w)ˣ) : Match (Matrix.GeneralLinearGroup.scalar (Fin n) u * g) (sc B u * g') := by
  refine IsNonScalar.match N hn hd hD (fun a e => h (u⁻¹ * a) ?_) fun p hp => ?_
  · rw [map_mul, ← e]; exact (Units.inv_mul_cancel_left (sc B u) _).symm
  · have := N.root _ _ _ hp
    have e : ∀ {A : Type} [Ring A] [Algebra (Ew E w) A] (y : A),
      aeval (algebraMap _ A u.val * y) p = aeval y (p.comp (C u.val * X)) := fun y => by simp [aeval_comp]
    obtain ⟨r, hr⟩ := m.2.dvd hn.pos m.1 ((e _).symm.trans this)
    refine (e g.val).trans ?_
    rw [hr, map_mul, Matrix.aeval_self_charpoly, zero_mul]
omit hd hD
variable (hϖ : Valued.v (ϖ : Ew E w) = WithZero.exp (-1 : ℤ)) (η : L.κ →* ℂ)
include hϖ
variable {t : ℕ} (h1 : ∀ u ≠ 0, η u ^ t = 1) (hq : orderOf ((Ideal.absNorm w.asIdeal : ℕ) : ZMod t) = n)
include h1 hq
end

noncomputable def cjR {H : Type} [Group H] (s : ℂ ≃+* ℂ) (σ : Rp H) : Rp H :=
  @Rp.mk H _ σ.Y _ (Module.compHom σ.Y s.symm.toRingHom) <|
    letI f : Module.End ℂ σ.Y →* @Module.End ℂ σ.Y _ _ (Module.compHom σ.Y s.symm.toRingHom) :=
      { toFun := fun T => @LinearMap.mk _ _ _ _ _ _ _ _ _ (_) (_) ⟨T, T.map_add⟩ fun z y => T.map_smul (s.symm z) y
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    f.comp σ.π
theorem isConjugateRep_conjugate {H : Type} [Group H] (s : ℂ ≃+* ℂ) (σ : Rp H) : IsConjugateRep s σ (cjR s σ) :=
  ⟨AddEquiv.refl σ.Y, fun z y => show z • y = s.symm (s z) • y by rw [s.symm_apply_apply], fun _ _ => rfl⟩
theorem supercuspidal_of_isConjugateRep {E : Type} [Field E] [NumberField E] {w : Pl E} {n : ℕ} {σ σ' : Rp (AutomorphicComparison.GLv (Fin n) w)}
    {s : ℂ ≃+* ℂ} (h : IsConjugateRep s σ σ') (hs : SCusp σ) : SCusp σ' := fun c hc y => by
  obtain ⟨e, h1, h2⟩ := h
  obtain ⟨y, rfl⟩ := e.surjective y
  have := hs c hc y
  induction this using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨k, hk, y, rfl⟩ := hz
    exact Submodule.subset_span ⟨k, hk, e y, by rw [map_sub, h2]⟩
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul a b _ hb => rw [h1]; exact Submodule.smul_mem _ _ hb
end DefiniteUnitaryGroup
end
