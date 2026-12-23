F = GF(1000039); r = F(12152);
f = defining_polynomial(K);
iszero(evaluate(f, r))
red = hom(K, F, r);
reduce_matrices(ρ) = [map_entries(red, M) for M in matrices(ρ)];
G3 = reduce_matrices.(ρ3);
