ρ3 = braid_group_representation(X, T, 3);
println(dim.(ρ3))
A, B = matrices(ρ3[9]);
is_diagonal(A), is_diagonal(B), A*B*A == B*A*B
