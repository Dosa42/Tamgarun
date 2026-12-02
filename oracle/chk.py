import os,subprocess,sys
from kyber_py.ml_kem import ML_KEM_1024 as K
exe=sys.argv[1]; n=int(sys.argv[2])
for t in range(n):
    c=os.urandom(96)
    o=subprocess.run([exe],input=c,capture_output=True,check=True).stdout.decode().split()
    pk,sk,ct,ss,ss2,ssbad=[bytes.fromhex(x) for x in o]
    ek,dk=K._keygen_internal(c[:32],c[32:64]); k,cc=K._encaps_internal(ek,c[64:96])
    bad=bytearray(ct); bad[5]^=1
    assert (pk,sk,ct,ss,ss2)==(ek,dk,cc,k,k), t
    assert ssbad==K.decaps(dk,bytes(bad)) and ssbad!=k, t
print(f"mlkem-native v1.3.0 ML-KEM-1024 == kyber-py on {n} random seeds (keygen, encaps, decaps, implicit-reject)")
