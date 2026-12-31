import Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.EulerProducts
import Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.AlgebraicProperties
import Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Main
import Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.FamiliesAndTraces
import Functoriality.SmallRank.LFunctions.DirichletSeriesPositivity.Places
import Functoriality.SmallRank.LFunctions.LandauLemma.ExponentBound
import Functoriality.SmallRank.LFunctions.LandauLemma.ConjugateParameter
section
open NumberField Filter Topology IsDedekindDomain Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData EulerProductAnalysis
namespace SteinbergAndConvergenceLemmas
open WeilDeligneTheory
theorem dual_par (B : Bas) (L : LocalGLRepresentationTheorems) {n} (x : Pt) (π : Cusp x.k (Fin n)) : π.dual.par x = dualP (π.par x) := by
  obtain ⟨a1, -, -, -, -, -, a7, -⟩ := B.locF _ n π x.v
  have R := (Classical.epsilon_spec L.ht : IsRecs rec').1 x
  let ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) x.v) := ⟨(π.loc x.v).Y,
    { toFun := fun g => (π.loc x.v).π (SymplecticTransfer.starGL g)
      map_one' := by rw [show SymplecticTransfer.starGL (1 : AutomorphicComparison.GLv (Fin n) x.v) = 1 from Units.ext (by
        simp only [SymplecticTransfer.starGL, inv_one, Units.val_one, transpose_one]
        exact submatrix_one_equiv Fin.revPerm), map_one]
      map_mul' := fun g h => by
        rw [← map_mul]; congr 1; refine Units.ext ?_
        simp only [SymplecticTransfer.starGL, _root_.mul_inv_rev, Units.val_mul, transpose_mul]
        exact (submatrix_mul_equiv _ _ Fin.rev Fin.revPerm Fin.rev).symm }⟩
  have h := a7 ρ ⟨LinearEquiv.refl _ _, fun _ _ => rfl⟩
  exact (R.iso _ _ (Equiv.refl _) ρ _ h.1 (((B.locF _ n _ x.v).2.2.1 ρ h).imp fun _ he g y => he g y)).symm.trans
    (R.dual _ _ _ a1.1 h.1 (L.gk x n _ ρ a1.1 ⟨LinearEquiv.refl _ _, fun _ _ => rfl⟩))
variable (B : Bas) (L : LocalGLRepresentationTheorems) (sha : ShalikaCuspidalComponentsGeneric) (ex : Exp) (rs : RS) (hE : WeilDeligneTheory.T.EpsLoc)
include B L sha ex rs hE
end SteinbergAndConvergenceLemmas
end AutomorphicRepresentationsGL
end
end
section
open NumberField Filter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData WeilDeligneTheory
namespace Ex
theorem flip_of {l : SymmetricPowerDeduction.Loc} (H : l.Laws) {φ : l.Par} (h : dualP φ = φ.map fun a => (l.dual a.1, a.2)) :
    φ.map (fun a => (a.1, -a.2)) = φ := by
  simpa [dualP, H.dual_dual] using congrArg (Multiset.map fun a : l.Irr × ℝ => (l.dual a.1, a.2)) h
theorem isLoc_bar {K : Type} [Field K] [NumberField K] {n : ℕ} {π π' : Cusp K (Fin n)} (e : π'.1 = T.conjFunctionSubmodule π.1)
    {v ρ} (h : π.IsLoc v ρ) : π'.IsLoc v (cj ρ) := by
  obtain ⟨g, j, j0, j1, j2⟩ := h
  refine ⟨(isComplexConjugateRep_conj ρ).good g, ⟨⟨fun y => star (j (ofC ρ.Y y)), fun a b => by simp⟩, fun c a => by simp⟩,
    fun z => j0 (LinearMap.ext fun y => star_eq_zero.1 (LinearMap.congr_fun z y)),
    fun y => e ▸ Loc.mem_conjSubmodule_iff.2 (by simpa using j1 _), fun g y => congrArg star (j2 g y)⟩
variable (W : WeilGroupTheorems) (B : Bas) (L : LocalGLRepresentationTheorems) (smo : StrongMultiplicityOne₃)
include B L smo
theorem bar_eq {K : TotallyRealSubfield} {n : ℕ} (π : Cusp K.K (Fin n)) (u : π.Unitary) : π.dual.1 = T.conjFunctionSubmodule π.1 := by
  let π' : Cusp K.K (Fin n) := ⟨_, (B.cusps _ n π).2.2.1⟩
  refine congrArg Subtype.val (smo _ _ π.dual π' (.of_forall fun v => ?_))
  have R := Lc.isRec L.ht (pt K v)
  have g := fun ρ : Cusp K.K (Fin n) => (B.locF _ _ ρ v).1.1
  exact R.inj _ _ _ (g _) (g _) ((SteinbergAndConvergenceLemmas.dual_par B L (pt K v) π).trans
    (R.dual _ _ _ (g _) (g _) ((B.locF _ _ π v).2.2.2.2.2.2.2 u π' rfl)).symm)
include W
theorem symm {K : TotallyRealSubfield} (π : UC K.K) : ∀ v, (π.par v).map (fun a => (a.1, -a.2)) = π.par v
  | .inl v => by
    have h := isLoc_bar (bar_eq B L smo π.1.2 π.2.2) (B.locF _ _ π.1.2 v).1
    exact flip_of (W.laws _) ((SteinbergAndConvergenceLemmas.dual_par B L (pt K v) π.1.2).symm.trans
      ((Red.rec_iso L.ht h.1 ((B.locF _ _ _ v).2.2.1 _ h)).symm.trans
        (langlandsParam_complexConjugate W L.ht L.z1 L.z93 (B.locF _ _ π.1.2 v).1.1 (isComplexConjugateRep_conj _))))
  | .inr w => by
    have h := (B.locInf _ _ π.1.2).1 ⟨w, K.tr.isReal w⟩
    exact flip_of laws_real (h.2.1.symm.trans (h.2.2.1 _ (bar_eq B L smo π.1.2 π.2.2)))
end Ex
end AutomorphicRepresentationsGL
end
end
