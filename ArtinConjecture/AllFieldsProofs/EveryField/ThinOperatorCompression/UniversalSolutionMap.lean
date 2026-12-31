import ArtinConjecture.AllFields.EveryField.LocalAtP.RatioDefs
import ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Points
import ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Operations
import ArtinConjecture.AllFields.EveryField.RankInduction.Representability
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ThinOperatorCompressionProduct.UniversalSolutionMap
open ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n : ℕ}

theorem map_plainToLadder : (uP O D Empty n).map (plainToLadder O D n) = plain (uS O D.K n) Empty.elim :=
  Pl.map_hom (Pl.plain_mem (fun a => Rep.universalSolution_coord_mem_maximalIdeal a) (fun a => a.elim))

omit [IsScal p O] in
theorem plain_dat : (plain (uS O D.K n) (Empty.elim : Empty → 𝒰 O D.K n)).toSol.dat = (uS O D.K n).dat := rfl

theorem data_local : IsLocalHom (data O D.K n) :=
  (Ser.isLocalHom_iff _).2 fun a => by rw [data, Dat.hom, Ser.ev_X (Rep.dat_mem Rep.universalSolution_coord_mem_maximalIdeal)]; exact Rep.dat_mem Rep.universalSolution_coord_mem_maximalIdeal a

theorem plainToLadder_comp_dataP : (plainToLadder O D n).comp (plainDataHom O D n) = data O D.K n := by
  have := data_local (O := O) (D := D) (n := n)
  refine (Ser.hom_ext _ _ fun i => ?_).symm
  have m : ∀ a, (uP O D Empty n).toSol.co a ∈ IsLocalRing.maximalIdeal _ := fun a => Pl.uP_mem' (.inl a)
  rw [AlgHom.comp_apply, plainDataHom, data, Dat.hom, Ser.ev_X (Rep.dat_mem Rep.universalSolution_coord_mem_maximalIdeal)]
  show _ = plainToLadder O D n (Ser.ev O (uP O D Empty n).toSol.dat.co (Ser.X O i))
  rw [Ser.ev_X (Rep.dat_mem m), ← Rep.dat_co_map]
  show _ = ((uP O D Empty n).toSol.dat.map (plainToLadder O D n).toRingHom).co i
  rw [← Sol.dat_map]
  show _ = ((uP O D Empty n).map (plainToLadder O D n)).toSol.dat.co i
  rw [map_plainToLadder, plain_dat]

end ArtinAllFieldsProofs.ThinOperatorCompressionProduct.UniversalSolutionMap
