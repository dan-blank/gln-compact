import GaussianModel.MaassForms.RemoteFields.Defs
import GaussianModel.MaassForms.RichFields.PointCalculus
import GaussianModel.Foundations.Statement.Nullstellensatz.MeanField
import GaussianModel.Foundations.Flag.Integrals

noncomputable section
namespace Maass.Remote
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Nullstellensatz Filter Topology Finset
variable {k K L Ω : Lin} [Tensor k] [Tensor K] [Tensor L] [Tensor Ω] (P : Spins)

def prodOn (Y : L.Sub Unit) (A : Finset ℕ) : L.Sub Unit := A.inf fun n => P.copy n Y

structure Products (s : ℝ) (u : Finset ℕ → RankOneConstantFlag K) : Prop where
  «on» (A : Finset ℕ) (t) : On (P.sites A) (u A t)
  scoresIn (A) : (u A).LawSupportedIn (Set.Icc 0 1)
  mean (A) : (u A).mean = s ^ #A
  antitone : Antitone u
  symm (π : Equiv.Perm ℕ) (A t) : perm (P.move π) (u A t) = u (A.image π) t

structure FlatPair (e : SitedFieldEmbedding K L) where
  F : Extension K
  M : Extension L
  τ : SitedFieldEmbedding F.Ω M.Ω
  flat : FlatExt F.j
  comm : τ.comp F.j = M.j.comp e

def FlatPair.test {e : SitedFieldEmbedding K L} (A : FlatPair e) (P : Spins) (ρ : RankOneConstantFlag A.F.Ω) (d : ℕ) (Z : L.Sub Unit) : ℝ :=
  (P.statePower (img A.τ.toEmb ρ) d).meanOn (A.M.j Z)

end Maass.Remote
