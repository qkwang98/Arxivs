ρ4 = braid_group_representation(X, T, 4);
β = [branching(ρ, ρ3) for ρ in ρ4];
G4 = [reduce_matrices(b.representation) for b in β];
# for each summand V_X(T_i,3) of V_X(T_j,4) with i in {7, 9}:
# i and the rank of the diagonal block of σ₃ for this summand
ranks(j) = [(B.source, rank(G4[j][3][B.range, B.range]))
            for B in β[j].blocks if B.source in (7, 9)];
for j in 1:12; println(j, ": ", ranks(j)); end
