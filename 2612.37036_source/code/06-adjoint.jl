Ad(j; space) =
    [map_entries(red, M) for M in adjoint_matrices(ρ3[j]; space)];
multiplicity(j, i) =
    length(intertwiner_basis(Ad(j; space=:sl), Ad(i; space=:End)));
println([multiplicity(7, i) for i in 1:12])
println([multiplicity(9, i) for i in 1:12])
