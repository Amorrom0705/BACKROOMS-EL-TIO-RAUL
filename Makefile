backrooms.x86_64: backrooms.c font.h
	gcc -std=gnu11 -O2 -o $@ backrooms.c -lX11 -lm -lpthread -ldl
clean:
	rm -f backrooms.x86_64
