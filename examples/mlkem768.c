#include <stdio.h>
#include <string.h>
#include <sys/random.h>
#include "tamgarun.h"

int main(void)
{
    uint8_t ek[1184], dk[2400], ct[1088], k1[32], k2[32], d_z[64], m[32];

    if (getrandom(d_z, sizeof d_z, 0) != sizeof d_z || getrandom(m, sizeof m, 0) != sizeof m)
        return 1;
    mlkem768_keypair_derand(ek, dk, d_z);           /* key pair */
    if (mlkem768_enc_derand(ct, k1, ek, m) != 0)    /* the other side: ciphertext and shared key */
        return 1;
    if (mlkem768_dec(k2, ct, dk) != 0)              /* this side: the same shared key */
        return 1;
    puts(memcmp(k1, k2, sizeof k1) == 0 ? "shared key: equal" : "shared key: different");
    return 0;
}
