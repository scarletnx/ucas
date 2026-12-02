/* Register-constant bitmask and packed-table macro synthesis. */
int
is_hex_punct(unsigned char c)
{
	if (c == 'a' || c == 'd' || c == 'g' || c == 'j' || c == 'm' ||
	    c == 'p' || c == 's' || c == 'v' || c == 'y')
		return 1;
	return 0;
}

int
tok_class(unsigned char c)
{
	if (c == 'a' || c == 'e' || c == 'i' || c == 'o' || c == 'u')
		return 1;
	if (c == 'b' || c == 'c' || c == 'd' || c == 'f')
		return 2;
	if (c == 'x' || c == 'y' || c == 'z')
		return 3;
	return 0;
}
