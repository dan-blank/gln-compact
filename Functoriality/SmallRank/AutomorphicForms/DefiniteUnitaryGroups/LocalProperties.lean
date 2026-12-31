import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.IntermediateStatements
import Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.UnitaryGroupDefs
import Functoriality.SmallRank.Adeles.AdelicGroups.MatrixGroups
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions
open AutomorphicComparison (Rp)
open WeilDeligneTheory (Mat Pt)

namespace DefiniteUnitaryGroup
section
variable (n : ℕ) {E : Type} [Field E] [NumberField E] [IsCMField E]
  (B : Type) [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  (C : AdConj E) (S : Finset (Pl E))

structure Setup where
  F : Frame n B C S
  Q : Hk F
  L : ∀ w ∈ S, LocDiv n B w
  D : Datum B n C S
  N : ReducedNormProperties n E B
  H : FrameFacts F
  fc : ∃ X : Finset (FiniteAdelicUnitaryGroup₄ B C), ∀ x, ∃ γ ∈ RationalPoints B C, ∃ a ∈ X, ∃ k ∈ F.K, x = γ * a * k
  fs : ∀ x : FiniteAdelicUnitaryGroup₄ B C, {k | k ∈ F.K ∧ x * k * x⁻¹ ∈ RationalPoints B C}.Finite
  hyp : ∀ w, conjPlace E w = w → HypFacts n B C w
  unr : ∀ w : Pl E, conjPlace E w = w → IsUnramifiedOverRat w
  ns : ∀ y : Ad E, y * C.c y = 1 → (∃ g : FiniteAdelicUnitaryGroup₄ B C, reducedNorm₂ n (Ad E) (g.1 : Ad E ⊗[E] B) = y) ∧
    ((∀ w, Valued.v (y w) = 1) → ∃ g ∈ F.K, reducedNorm₂ n (Ad E) (g.1 : Ad E ⊗[E] B) = y)
  nc : ∀ w ∉ S, conjPlace E w ≠ w →
    ¬ IsCompact {s : FiniteAdelicUnitaryGroup₄ B C | s ∈ LocalUnitarySubgroup₂ B C w ∧ reducedNorm₂ n (Ad E) (s.1 : Ad E ⊗[E] B) = 1}

variable {n B C S}
variable (Z : Setup n B C S)
include Z in
theorem Setup.nS {w : Pl E} (hw : conjPlace E w = w) : w ∉ S := fun h => (Z.D.spl w h).1 hw
include Z in
theorem Setup.cS {w : Pl E} (hw : w ∉ S) : conjPlace E w ∉ S := fun h => hw (cPl_cPl w ▸ (Z.D.spl _ h).2)

noncomputable def Setup.idx (w : Pl E) (h : w ∉ S) (h' : conjPlace E w ≠ w) : HeckeOperatorIndex₃ Z.F :=
  ⟨⟨w, Z.F.ψ w h, (exists_unif w).choose⟩, h, h', Z.F.O_spl w h, (exists_unif w).choose_spec⟩
end

section rp
variable {H : Type} [Group H]
def IsHeckeSumScalarOnFixed (σ : Rp H) (K : Subgroup H) (J : Finset H) (t : ℂ) : Prop :=
  ∀ y : σ.Y, (∀ k ∈ K, σ.π k y = y) → ∑ j ∈ J, σ.π j y = t • y
theorem IsHeckeSumScalarOnFixed.aut {σ σ' : Rp H} {K J t} {s : ℂ ≃+* ℂ} (e : IsConjugateRep s σ σ') (h : IsHeckeSumScalarOnFixed σ K J t) :
    IsHeckeSumScalarOnFixed σ' K J (s t) := fun y hy => by
  obtain ⟨e, e1, e2⟩ := e
  obtain ⟨y, rfl⟩ := e.surjective y
  rw [← e1, ← h y fun k hk => e.injective (by rw [e2, hy k hk]), map_sum]
  simp [e2]
theorem isConjugateRep_refl_of_iso {σ σ' : Rp H} (e : AutomorphicRepresentationsGL.IsIsomorphicRep σ σ') : IsConjugateRep (RingEquiv.refl ℂ) σ σ' :=
  let ⟨e, h⟩ := e; ⟨e.toAddEquiv, fun c y => e.map_smul c y, h⟩
theorem fixes_aut {σ σ' : Rp H} {K} {s : ℂ ≃+* ℂ} (e : IsConjugateRep s σ σ') (h : AutomorphicRepresentationsGL.Fixes σ K) :
    AutomorphicRepresentationsGL.Fixes σ' K := by
  obtain ⟨e, -, e2⟩ := e
  obtain ⟨y, y0, h⟩ := h
  exact ⟨e y, by simpa using y0, fun k hk => by rw [← e2, h k hk]⟩
theorem IsHeckeSumScalarOnFixed.uniq {σ : Rp H} {K J t t'} (f : AutomorphicRepresentationsGL.Fixes σ K) (h : IsHeckeSumScalarOnFixed σ K J t) (h' : IsHeckeSumScalarOnFixed σ K J t') : t = t' :=
  let ⟨y, y0, hy⟩ := f; smul_left_injective ℂ y0 ((h y hy).symm.trans (h' y hy))
theorem repIso_symm₇ {σ σ' : Rp H} (e : AutomorphicRepresentationsGL.IsIsomorphicRep σ σ') : AutomorphicRepresentationsGL.IsIsomorphicRep σ' σ :=
  let ⟨e, h⟩ := e; ⟨e.symm, fun g y => e.injective (by simp [h])⟩
theorem repIso_trans₆ {σ σ' σ'' : Rp H} (e : AutomorphicRepresentationsGL.IsIsomorphicRep σ σ') (f : AutomorphicRepresentationsGL.IsIsomorphicRep σ' σ'') : AutomorphicRepresentationsGL.IsIsomorphicRep σ σ'' :=
  let ⟨e, h⟩ := e; let ⟨f, h'⟩ := f; ⟨e.trans f, fun g y => by simp [h, h']⟩
end rp
section
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {n : ℕ} {σ σ' σ'' : Rp (AutomorphicComparison.GLv (Fin n) w)}
theorem UT_iff_exists_unramified_character_twist : IsUnramifiedTwist σ σ' ↔ ∃ χ : (Ew E w)ˣ →* ℂˣ, (∀ u : (Ew E w)ˣ, Valued.v (u : Ew E w) = 1 → χ u = 1) ∧
    ∃ e : σ.Y ≃ₗ[ℂ] σ'.Y, ∀ g y,
      e (σ.π g y) = (χ (Matrix.GeneralLinearGroup.det g) : ℂ) • σ'.π g (e y) := Iff.rfl
theorem IsUnramifiedTwist.of_iso (e : AutomorphicRepresentationsGL.IsIsomorphicRep σ σ') : IsUnramifiedTwist σ σ' :=
  let ⟨e, h⟩ := e; UT_iff_exists_unramified_character_twist.2 ⟨1, fun _ _ => rfl, e, fun g y => by simp [h]⟩
theorem IsUnramifiedTwist.symm (h : IsUnramifiedTwist σ σ') : IsUnramifiedTwist σ' σ := by
  obtain ⟨χ, a, e, h⟩ := UT_iff_exists_unramified_character_twist.1 h
  refine UT_iff_exists_unramified_character_twist.2 ⟨χ⁻¹, fun u hu => by simp [a u hu], e.symm, fun g y => e.injective ?_⟩
  simp [h, smul_smul]
theorem IsUnramifiedTwist.trans (h : IsUnramifiedTwist σ σ') (h' : IsUnramifiedTwist σ' σ'') : IsUnramifiedTwist σ σ'' := by
  obtain ⟨χ, a, e, h⟩ := UT_iff_exists_unramified_character_twist.1 h
  obtain ⟨χ', a', e', h'⟩ := UT_iff_exists_unramified_character_twist.1 h'
  exact UT_iff_exists_unramified_character_twist.2 ⟨χ * χ', fun u hu => by simp [a u hu, a' u hu], e.trans e', fun g y => by
    simp [h, h', smul_smul]⟩
end

section
variable {k : Fld} [NumberField k] [IsCMField k]
  {B : Type} [DivisionRing B] [Algebra k B] [StarRing B] [StarModule k B] [FiniteDimensional k B] {n : ℕ}
  {C : AdConj k} {S : Finset (Pl k)} {l : ℕ} [Fact l.Prime] (c : Coef B n C S l) (ι : Ql l ≃+* ℂ)
  (Z : Setup n B C S)
def Loc (k : Fld) [NumberField k] (n : ℕ) : Prop := ∀ (Pi : AutomorphicRepresentationsGL.Cusp k (Fin n)) w,
  Pi.IsLoc w (Pi.loc w) ∧ ∀ σ, Pi.IsLoc w σ → AutomorphicRepresentationsGL.IsIsomorphicRep σ (Pi.loc w)

noncomputable def tS (Pi : AutomorphicRepresentationsGL.Cusp k (Fin n)) (i : HeckeOperatorIndex₃ Z.F) : ℂ :=
  Classical.epsilon (IsHeckeSumScalarOnFixed (Pi.loc i.1.1) (SymplecticTransfer.IntegralGLSubgroup _ _) ((Z.Q.J i).image (splitPlaceProjection C i.1.2.1)))

theorem heckeEigenvalue_eq_sum_satake (T : FirstHeckeOperatorFrobeniusTrace) (hn : 0 < n) (hL : Loc k n) (Pi : AutomorphicRepresentationsGL.Cusp k (Fin n)) (i : HeckeOperatorIndex₃ Z.F)
    (h : (Pi.loc i.1.1).Sph) : IsHeckeSumScalarOnFixed (Pi.loc i.1.1) (SymplecticTransfer.IntegralGLSubgroup _ _) ((Z.Q.J i).image (splitPlaceProjection C i.1.2.1)) (tS Z Pi i) ∧
    ∀ P hP ho, tS Z Pi i =
      (SymmetricPowerDeduction.Loc.sat (AutomorphicRepresentationsGL.rec' (pt i.1.1 P hP ho) _ ((Pi.loc i.1.1).tw ((1 - (n : ℂ)) / 2)))).sum := by
  have a : ∀ P hP ho, IsHeckeSumScalarOnFixed (Pi.loc i.1.1) (SymplecticTransfer.IntegralGLSubgroup _ _) ((Z.Q.J i).image (splitPlaceProjection C i.1.2.1))
      (SymmetricPowerDeduction.Loc.sat (AutomorphicRepresentationsGL.rec' (pt i.1.1 P hP ho) _ ((Pi.loc i.1.1).tw ((1 - (n : ℂ)) / 2)))).sum :=
    fun P hP ho => T (pt i.1.1 P hP ho) n _ _ _ _ hn (hL Pi _).1.1 h i.2.2.2.2 (Z.Q.eq i) (Z.Q.repsL i)
  obtain ⟨P, hP, ho⟩ := WeilDeligneTheory.exists_over k i.1.1
  have b := Classical.epsilon_spec ⟨_, a P hP ho⟩
  exact ⟨b, fun P hP ho => b.uniq h (a P hP ho)⟩

variable {c ι}
def Same' (π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → (∀ j, Fin (c.d j)) → ℂ)) (Pi : AutomorphicRepresentationsGL.Cusp k (Fin n)) : Prop :=
  ∀ w ∉ S, conjPlace k w ≠ w → ∀ ψ : Spl B n w, ∃ σ, Comp (c.τ ι) π ψ σ ∧ Pi.IsLoc w σ

theorem eigen (T : FirstHeckeOperatorFrobeniusTrace) (hn : 0 < n) (hL : Loc k n) {π Pi} (hπ : Const (RationalPoints B C) (c.τ ι) π)
    (h : Same' (ι := ι) π Pi) (i : HeckeOperatorIndex₃ Z.F) (hs : (Pi.loc i.1.1).Sph) {v} (hv : v ∈ π)
    (hf : ∀ k ∈ Z.F.K ⊓ LocalUnitarySubgroup₂ B C i.1.1, act (c.τ ι) k v = v) :
    ∑ j ∈ Z.Q.J i, act (c.τ ι) j v = tS Z Pi i • v := by
  obtain ⟨σ, a, b⟩ := h _ i.2.1 i.2.2.1 i.1.2.1
  exact hecke_scalar Z.H Z.Q hπ i a _ ((heckeEigenvalue_eq_sum_satake Z T hn hL Pi i hs).1.aut
    (isConjugateRep_refl_of_iso (repIso_symm₇ ((hL Pi _).2 σ b)))) hv hf
end
end DefiniteUnitaryGroup
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions
open CellEstimates.HeckeCongruences (forms Place IsHecke cyc)

set_option linter.unusedSectionVars false
namespace DefiniteUnitaryGroup

section hk
variable {G O : Type} [Group G] [CommRing O] {K : Subgroup G} {θ : K →* O}
theorem reps_perm {V : Type} [AddCommMonoid V] {L : Subgroup G} {g : G} {J : Finset G} (h : IsReps L g J)
    (f : G → V) (hf : ∀ x, ∀ k ∈ L, f (x * k) = f x) {u : G} (hu : u ∈ L) :
    ∑ j ∈ J, f (u * j) = ∑ j ∈ J, f j := by
  have ex : ∀ u ∈ L, ∀ j ∈ J, ∃! j', j' ∈ J ∧ j'⁻¹ * (u * j) ∈ L := fun u hu j hj => by
    obtain ⟨a, ha, b, hb, rfl⟩ := h.1 j hj
    simpa only [mul_assoc] using h.2 (u * a) (mul_mem hu ha) b hb
  choose! p hp hp' using ex
  have inv : ∀ u ∈ L, ∀ j ∈ J, p u⁻¹ (p u j) = j := fun u hu j hj =>
    (hp' u⁻¹ (inv_mem hu) _ (hp u hu j hj).1 j ⟨hj, by
      simpa [mul_assoc] using inv_mem (hp u hu j hj).2⟩).symm
  refine Finset.sum_nbij' (p u) (p u⁻¹) (fun j hj => (hp u hu j hj).1)
    (fun j hj => (hp _ (inv_mem hu) j hj).1) (inv u hu) (fun j hj => by
      simpa using inv u⁻¹ (inv_mem hu) j hj) fun j hj => ?_
  rw [← hf (p u j) _ (hp u hu j hj).2]; simp

def heckeOp (Γ : Subgroup G) (p : Place K θ) {g : G} {J : Finset G} (hg : g ∈ p.loc)
    (h : IsReps (K ⊓ p.loc) g J) : Module.End O (forms Γ K θ) where
  toFun f := ⟨fun x => ∑ j ∈ J, f.1 (x * j), fun γ hγ x => by simp only [mul_assoc, f.2.1 γ hγ],
    fun x k => by
      obtain ⟨u, hu, c, hc, e, e'⟩ := CellEstimates.HeckeCongruences.split' p k
      rw [e', Finset.mul_sum, ← reps_perm h (fun j => θ c * f.1 (x * j)) (fun y a ha => by
        have := f.2.2 (x * y) ⟨a, ha.1⟩
        rw [p.triv ⟨a, ha.1⟩ ha.2, one_mul] at this
        simp only [← mul_assoc, this]) hu]
      refine Finset.sum_congr rfl fun j hj => ?_
      obtain ⟨a, ha, b, hb, rfl⟩ := h.1 j hj
      rw [← f.2.2, e, mul_assoc x, mul_assoc u, ← p.comm _ (mul_mem (mul_mem ha.2 hg) hb.2) _ hc]
      simp only [mul_assoc]⟩
  map_add' _ _ := Subtype.ext (funext fun x => by simp [Finset.sum_add_distrib])
  map_smul' _ _ := Subtype.ext (funext fun x => by simp [Finset.mul_sum])
end hk

variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} {S : Finset (Pl E)}

variable (B C) in
noncomputable def jG : unitary B →* FiniteAdelicUnitaryGroup₄ B C :=
  ((Units.map (Algebra.TensorProduct.includeRight (R := E) (A := Ad E) (B := B)).toRingHom.toMonoidHom).comp
    Unitary.toUnits).codRestrict _ fun b => by
      change dag B _ (1 ⊗ₜ b.1) * (1 ⊗ₜ b.1) = 1
      simp [dagger_tmul₂, Algebra.TensorProduct.one_def]

theorem incl_inj : Function.Injective
    (Algebra.TensorProduct.includeRight (R := E) (A := Ad E) (B := B)) := by
  obtain ⟨P, hP⟩ := Ideal.exists_maximal (𝓞 E)
  let w : Pl E := ⟨P, hP.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hP (RingOfIntegers.not_isField E)⟩
  have : Nontrivial (Ad E) := (ev w).toRingHom.domain_nontrivial
  have : Nontrivial (Ad E ⊗[E] B) := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left
    E (Ad E) B (algebraMap E B).injective
  exact RingHom.injective (Algebra.TensorProduct.includeRight (R := E) (A := Ad E) (B := B)).toRingHom

theorem range_jG_eq_rationalPoints : (jG B C).range = RationalPoints B C := by
  ext g
  refine ⟨fun ⟨b, e⟩ => ⟨Unitary.toUnits b, congrArg Subtype.val e⟩, fun ⟨b, e⟩ => ?_⟩
  have e' : (1 : Ad E) ⊗ₜ[E] (b : B) = g.1 := congrArg Units.val e
  have : star (b : B) * b = 1 := incl_inj (E := E) (by
    have := g.2
    change dag B _ g.1.1 * g.1.1 = 1 at this
    rw [← e'] at this
    simpa [dagger_tmul₂, Algebra.TensorProduct.one_def] using this)
  exact ⟨⟨b, this, mul_eq_one_comm.1 this⟩, Subtype.ext (Units.ext e')⟩

variable (Z : Setup n B C S)
include Z
noncomputable def Setup.Nrd : FiniteAdelicUnitaryGroup₄ B C →* (Ad E)ˣ := MonoidHom.toHomUnits
  { toFun := fun g => reducedNorm₂ n (Ad E) (g.1 : Ad E ⊗[E] B)
    map_one' := Z.N.one _
    map_mul' := fun _ _ => Z.N.mul _ _ _ }
omit Z in
theorem integralGLSubgroup_range {w : Pl E} (x : GL (Fin n) (Ew E w)) : x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n) ↔
    x ∈ (Matrix.GeneralLinearGroup.map (n := Fin n)
      (algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E))).range := by
  have nv : ∀ y : Ew E w, ‖y‖ ≤ 1 ↔ y ∈ w.adicCompletionIntegers E := fun y =>
    Valued.toNormedField.norm_le_one_iff
  rw [SymplecticTransfer.mem_integralGLSubgroup]
  refine ⟨fun ⟨a, b⟩ => ?_, ?_⟩
  · have inj : Function.Injective (RingHom.mapMatrix (m := Fin n)
        (algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E))) :=
      fun _ _ h => Matrix.ext fun i j => Subtype.ext (congrFun (congrFun h i) j)
    exact ⟨⟨Matrix.of fun i j => ⟨_, (nv _).1 (a i j)⟩, Matrix.of fun i j => ⟨_, (nv _).1 (b i j)⟩,
      inj (by rw [map_mul, map_one]; exact x.mul_inv), inj (by rw [map_mul, map_one]; exact x.inv_mul)⟩,
      Units.ext rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨fun i j => (nv _).2 (y.val i j).2, fun i j => (nv _).2 (y⁻¹.val i j).2⟩

variable {O : Type} [CommRing O] (θ : Z.F.K →* O) (hθ : ∀ k : Z.F.K, (∀ w ∈ S, prG C w k.1 = 1) → θ k = 1)
noncomputable def Setup.place (i : HeckeOperatorIndex₃ Z.F) : Place Z.F.K θ where
  loc := LocalUnitarySubgroup₂ B C i.1.1
  away := Z.F.K ⊓ TrivialComponentsSubgroup B C {i.1.1, conjPlace E i.1.1}
  away_le := inf_le_left
  comm g hg c hc := Z.H.cm _ g hg c hc.2
  split k hk := by
    obtain ⟨a, ha, b1, b2, -⟩ := Z.H.dec' i.1.1 k
    exact ⟨a, ha, _, ⟨Z.F.K.mul_mem hk (Z.F.K.inv_mem (b2 hk)), b1⟩, by rw [Z.H.cm _ a ha _ b1]; simp⟩
  triv k hk := hθ k fun w hw => mem_Gv'.1 hk w (fun e => i.2.1 (e ▸ hw)) fun e => Z.cS i.2.1 (e ▸ hw)
noncomputable def Setup.T (i : HeckeOperatorIndex₃ Z.F) : Module.End O (forms (jG B C).range Z.F.K θ) :=
  heckeOp _ (Z.place θ hθ i) (Z.Q.mem i) (Z.Q.reps i)

end DefiniteUnitaryGroup
end
